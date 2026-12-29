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
local instance BenzenoidSixGap16PartitionedV1LPDec : DecidableEq LPoly := lpDecEq

def SixGap16Row0 : LPoly := [(1,(0,0,0,0,0,0))]
def SixGap16CertRow0 : CertRow := ([],[])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap16CompRow0 :
    normGapLP SixGap16Row0 = normGapLP (compLP SixGap16CertRow0.1 SixGap16CertRow0.2) := by decide +kernel

def SixGap16Row1 : LPoly := [(28,(0,0,0,0,0,0))]
def SixGap16CertRow1 : CertRow := ([],[])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap16CompRow1 :
    normGapLP SixGap16Row1 = normGapLP (compLP SixGap16CertRow1.1 SixGap16CertRow1.2) := by decide +kernel

def SixGap16Row2 : LPoly := [(335,(0,0,0,0,0,0))]
def SixGap16CertRow2 : CertRow := ([],[])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap16CompRow2 :
    normGapLP SixGap16Row2 = normGapLP (compLP SixGap16CertRow2.1 SixGap16CertRow2.2) := by decide +kernel

def SixGap16Row3 : LPoly := [(1,(-1,0,0,0,0,0)),(1,(-1,0,0,0,1,0)),(1,(0,-1,0,0,0,0)),(1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,0)),(1,(0,0,0,-1,0,1)),(2245,(0,0,0,0,0,0)),(1,(0,0,0,1,0,-1)),(1,(0,0,0,1,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,0)),(1,(1,0,0,0,-1,0)),(1,(1,0,0,0,0,0))]
def SixGap16CertRow3 : CertRow := ([],[(2,(0,0,0,1,0,-1)),(2,(1,0,0,0,-1,0)),(2,(0,0,0,-1,0,0)),(2,(0,0,-1,0,0,0)),(2,(0,-1,0,0,0,0)),(2,(-1,0,0,0,0,0))])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap16CompRow3 :
    normGapLP SixGap16Row3 = normGapLP (compLP SixGap16CertRow3.1 SixGap16CertRow3.2) := by decide +kernel

def SixGap16Row4 : LPoly := [(18,(-1,0,0,0,0,0)),(17,(-1,0,0,0,1,0)),(17,(0,-1,0,0,0,0)),(20,(0,0,-1,0,0,0)),(18,(0,0,0,-1,0,0)),(19,(0,0,0,-1,0,1)),(9281,(0,0,0,0,0,0)),(19,(0,0,0,1,0,-1)),(18,(0,0,0,1,0,0)),(20,(0,0,1,0,0,0)),(17,(0,1,0,0,0,0)),(17,(1,0,0,0,-1,0)),(18,(1,0,0,0,0,0))]
def SixGap16CertRow4 : CertRow := ([],[(38,(0,0,0,1,0,-1)),(34,(1,0,0,0,-1,0)),(36,(0,0,0,-1,0,0)),(40,(0,0,-1,0,0,0)),(34,(0,-1,0,0,0,0)),(36,(-1,0,0,0,0,0))])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap16CompRow4 :
    normGapLP SixGap16Row4 = normGapLP (compLP SixGap16CertRow4.1 SixGap16CertRow4.2) := by decide +kernel

def typedRow0 : LPoly := [(1,(-1,-1,0,0,0,0)),(1,(-1,0,0,-1,0,0)),(1,(-1,0,0,-1,1,1)),(130,(-1,0,0,0,0,0)),(118,(-1,0,0,0,1,0)),(1,(-1,0,0,1,1,0)),(1,(-1,1,0,0,1,0)),(1,(0,-1,-1,0,0,0)),(115,(0,-1,0,0,0,0)),(160,(0,0,-1,0,0,0)),(130,(0,0,0,-1,0,0)),(144,(0,0,0,-1,0,1)),(1,(0,0,0,0,-1,0)),(1,(0,0,0,0,0,-1)),(24570,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(1,(0,0,0,0,1,0)),(144,(0,0,0,1,0,-1)),(130,(0,0,0,1,0,0)),(160,(0,0,1,0,0,0))]
def typedRow1 : LPoly := [(115,(0,1,0,0,0,0)),(1,(0,1,1,0,0,0)),(1,(1,-1,0,0,-1,0)),(1,(1,0,0,-1,-1,0)),(118,(1,0,0,0,-1,0)),(130,(1,0,0,0,0,0)),(1,(1,0,0,1,-1,-1)),(1,(1,0,0,1,0,0)),(1,(1,1,0,0,0,0))]
def SixGap16Row5 : LPoly := (typedRow0++typedRow1)
def SixGap16CertRow5 : CertRow := ([],[(288,(0,0,0,1,0,-1)),(236,(1,0,0,0,-1,0)),(2,(1,0,0,1,-1,-1)),(260,(0,0,0,-1,0,0)),(2,(0,0,0,0,0,-1)),(2,(1,0,0,-1,-1,0)),(320,(0,0,-1,0,0,0)),(230,(0,-1,0,0,0,0)),(2,(1,-1,0,0,-1,0)),(2,(0,-1,-1,0,0,0)),(260,(-1,0,0,0,0,0)),(2,(0,0,0,0,-1,0)),(2,(-1,0,0,-1,0,0)),(2,(-1,-1,0,0,0,0))])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap16CompRow5 :
    normGapLP SixGap16Row5 = normGapLP (compLP SixGap16CertRow5.1 SixGap16CertRow5.2) := by decide +kernel

def typedRow2 : LPoly := [(12,(-1,-1,0,0,0,0)),(1,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,1,0)),(13,(-1,0,0,-1,0,0)),(1,(-1,0,0,-1,0,1)),(13,(-1,0,0,-1,1,1)),(484,(-1,0,0,0,0,0)),(431,(-1,0,0,0,1,0)),(-1,(-1,0,0,0,1,1)),(1,(-1,0,0,1,0,-1)),(12,(-1,0,0,1,1,0)),(1,(-1,0,1,0,0,0)),(1,(-1,0,1,0,1,0)),(11,(-1,1,0,0,1,0)),(14,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,0,0)),(1,(0,-1,0,-1,0,1)),(-1,(0,-1,0,0,-1,0)),(399,(0,-1,0,0,0,0)),(1,(0,-1,0,1,0,-1))]
def typedRow3 : LPoly := [(1,(0,-1,0,1,0,0)),(1,(0,0,-1,-1,0,0)),(1,(0,0,-1,-1,0,1)),(659,(0,0,-1,0,0,0)),(1,(0,0,-1,1,0,-1)),(1,(0,0,-1,1,0,0)),(-1,(0,0,0,-1,-1,0)),(486,(0,0,0,-1,0,0)),(560,(0,0,0,-1,0,1)),(12,(0,0,0,0,-1,0)),(14,(0,0,0,0,0,-1)),(41869,(0,0,0,0,0,0)),(14,(0,0,0,0,0,1)),(12,(0,0,0,0,1,0)),(560,(0,0,0,1,0,-1)),(486,(0,0,0,1,0,0)),(-1,(0,0,0,1,1,0)),(1,(0,0,1,-1,0,0)),(1,(0,0,1,-1,0,1)),(659,(0,0,1,0,0,0))]
def typedRow4 : LPoly := [(1,(0,0,1,1,0,-1)),(1,(0,0,1,1,0,0)),(1,(0,1,0,-1,0,0)),(1,(0,1,0,-1,0,1)),(399,(0,1,0,0,0,0)),(-1,(0,1,0,0,1,0)),(1,(0,1,0,1,0,-1)),(1,(0,1,0,1,0,0)),(14,(0,1,1,0,0,0)),(11,(1,-1,0,0,-1,0)),(1,(1,0,-1,0,-1,0)),(1,(1,0,-1,0,0,0)),(12,(1,0,0,-1,-1,0)),(1,(1,0,0,-1,0,1)),(-1,(1,0,0,0,-1,-1)),(431,(1,0,0,0,-1,0)),(484,(1,0,0,0,0,0)),(13,(1,0,0,1,-1,-1)),(1,(1,0,0,1,0,-1)),(13,(1,0,0,1,0,0))]
def typedRow5 : LPoly := [(1,(1,0,1,0,-1,0)),(1,(1,0,1,0,0,0)),(12,(1,1,0,0,0,0))]
def SixGap16Row6 : LPoly := ((typedRow2++typedRow3)++(typedRow4++typedRow5))
def typedRow6 : Residual := [(1120,(0,0,0,1,0,-1)),(850,(1,0,0,0,-1,0)),(26,(1,0,0,1,-1,-1)),(972,(0,0,0,-1,0,0)),(24,(0,0,0,0,0,-1)),(24,(1,0,0,-1,-1,0)),(2,(0,0,-1,1,0,0)),(2,(-1,0,-1,0,1,0)),(2,(0,0,-1,-1,0,1)),(1318,(0,0,-1,0,0,0)),(2,(0,0,-1,1,0,-1)),(2,(1,0,-1,0,-1,0)),(2,(0,0,-1,-1,0,0)),(2,(0,-1,0,1,0,0)),(2,(0,-1,0,-1,0,1)),(798,(0,-1,0,0,0,0)),(2,(0,-1,0,1,0,-1)),(22,(1,-1,0,0,-1,0)),(2,(0,-1,0,-1,0,0)),(28,(0,-1,-1,0,0,0))]
def typedRow7 : Residual := [(2,(-1,0,1,0,0,0)),(2,(-1,0,0,-1,0,1)),(968,(-1,0,0,0,0,0)),(2,(-1,0,0,1,0,-1)),(24,(0,0,0,0,-1,0)),(22,(-1,0,0,-1,0,0)),(2,(-1,0,-1,0,0,0)),(20,(-1,-1,0,0,0,0))]
def SixGap16CertRow6 : CertRow := ([(2,(1,0,0,0,-1,0),(0,0,0,0,0,-1)),(2,(1,0,0,0,-1,0),(-1,0,0,-1,0,0)),(2,(1,0,0,0,-1,0),(-1,-1,0,0,0,0))],(typedRow6++typedRow7))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap16CompRow6 :
    normGapLP SixGap16Row6 = normGapLP (compLP SixGap16CertRow6.1 SixGap16CertRow6.2) := by decide +kernel

def typedRow8 : LPoly := [(1,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,-1,0,0)),(53,(-1,-1,0,0,0,0)),(10,(-1,0,-1,0,0,0)),(10,(-1,0,-1,0,1,0)),(63,(-1,0,0,-1,0,0)),(10,(-1,0,0,-1,0,1)),(64,(-1,0,0,-1,1,1)),(1,(-1,0,0,0,0,-1)),(995,(-1,0,0,0,0,0)),(889,(-1,0,0,0,1,0)),(-10,(-1,0,0,0,1,1)),(10,(-1,0,0,1,0,-1)),(54,(-1,0,0,1,1,0)),(10,(-1,0,1,0,0,0)),(10,(-1,0,1,0,1,0)),(1,(-1,1,0,-1,1,1)),(46,(-1,1,0,0,1,0)),(1,(-1,1,0,1,1,0)),(1,(-1,1,1,0,1,0))]
def typedRow9 : LPoly := [(72,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,-1,0)),(8,(0,-1,0,-1,0,0)),(8,(0,-1,0,-1,0,1)),(-8,(0,-1,0,0,-1,0)),(762,(0,-1,0,0,0,0)),(8,(0,-1,0,1,0,-1)),(8,(0,-1,0,1,0,0)),(10,(0,0,-1,-1,0,0)),(11,(0,0,-1,-1,0,1)),(1497,(0,0,-1,0,0,0)),(11,(0,0,-1,1,0,-1)),(10,(0,0,-1,1,0,0)),(-9,(0,0,0,-1,-1,0)),(1010,(0,0,0,-1,0,0)),(1198,(0,0,0,-1,0,1)),(1,(0,0,0,-1,1,1)),(1,(0,0,0,0,-1,-1)),(54,(0,0,0,0,-1,0)),(72,(0,0,0,0,0,-1))]
def typedRow10 : LPoly := [(45014,(0,0,0,0,0,0)),(72,(0,0,0,0,0,1)),(54,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(1,(0,0,0,1,-1,-1)),(1198,(0,0,0,1,0,-1)),(1010,(0,0,0,1,0,0)),(-9,(0,0,0,1,1,0)),(10,(0,0,1,-1,0,0)),(11,(0,0,1,-1,0,1)),(1497,(0,0,1,0,0,0)),(11,(0,0,1,1,0,-1)),(10,(0,0,1,1,0,0)),(8,(0,1,0,-1,0,0)),(8,(0,1,0,-1,0,1)),(762,(0,1,0,0,0,0)),(-8,(0,1,0,0,1,0)),(8,(0,1,0,1,0,-1)),(8,(0,1,0,1,0,0)),(1,(0,1,0,1,1,0))]
def typedRow11 : LPoly := [(72,(0,1,1,0,0,0)),(1,(1,-1,-1,0,-1,0)),(1,(1,-1,0,-1,-1,0)),(46,(1,-1,0,0,-1,0)),(1,(1,-1,0,1,-1,-1)),(10,(1,0,-1,0,-1,0)),(10,(1,0,-1,0,0,0)),(54,(1,0,0,-1,-1,0)),(10,(1,0,0,-1,0,1)),(-10,(1,0,0,0,-1,-1)),(889,(1,0,0,0,-1,0)),(995,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1)),(64,(1,0,0,1,-1,-1)),(10,(1,0,0,1,0,-1)),(63,(1,0,0,1,0,0)),(10,(1,0,1,0,-1,0)),(10,(1,0,1,0,0,0)),(53,(1,1,0,0,0,0)),(1,(1,1,0,1,0,0))]
def typedRow12 : LPoly := [(1,(1,1,1,0,0,0))]
def SixGap16Row7 : LPoly := ((typedRow8++typedRow9)++(typedRow10++(typedRow11++typedRow12)))
def typedRow13 : Residual := [(2396,(0,0,0,1,0,-1)),(1670,(1,0,0,0,-1,0)),(128,(1,0,0,1,-1,-1)),(2020,(0,0,0,-1,0,0)),(104,(0,0,0,0,0,-1)),(108,(1,0,0,-1,-1,0)),(20,(0,0,-1,1,0,0)),(20,(-1,0,-1,0,1,0)),(22,(0,0,-1,-1,0,1)),(2994,(0,0,-1,0,0,0)),(22,(0,0,-1,1,0,-1)),(20,(1,0,-1,0,-1,0)),(20,(0,0,-1,-1,0,0)),(16,(0,-1,0,1,0,0)),(16,(0,-1,0,-1,0,1)),(1524,(0,-1,0,0,0,0)),(16,(0,-1,0,1,0,-1)),(92,(1,-1,0,0,-1,0)),(2,(1,-1,0,1,-1,-1)),(16,(0,-1,0,-1,0,0))]
def typedRow14 : Residual := [(2,(1,-1,0,-1,-1,0)),(144,(0,-1,-1,0,0,0)),(2,(1,-1,-1,0,-1,0)),(20,(-1,0,1,0,0,0)),(20,(-1,0,0,-1,0,1)),(1990,(-1,0,0,0,0,0)),(20,(-1,0,0,1,0,-1)),(108,(0,0,0,0,-1,0)),(2,(0,0,0,1,-1,-1)),(90,(-1,0,0,-1,0,0)),(2,(-1,0,0,0,0,-1)),(2,(0,0,0,0,-1,-1)),(20,(-1,0,-1,0,0,0)),(74,(-1,-1,0,0,0,0)),(2,(-1,-1,0,-1,0,0)),(2,(0,-1,0,-1,-1,0)),(2,(-1,-1,-1,0,0,0))]
def SixGap16CertRow7 : CertRow := ([(20,(1,0,0,0,-1,0),(0,0,0,0,0,-1)),(18,(1,0,0,0,-1,0),(-1,0,0,-1,0,0)),(16,(1,0,0,0,-1,0),(-1,-1,0,0,0,0))],(typedRow13++typedRow14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap16CompRow7 :
    normGapLP SixGap16Row7 = normGapLP (compLP SixGap16CertRow7.1 SixGap16CertRow7.2) := by decide +kernel

def typedRow15 : LPoly := [(9,(-1,-1,-1,0,0,0)),(7,(-1,-1,0,-1,0,0)),(1,(-1,-1,0,-1,0,1)),(107,(-1,-1,0,0,0,0)),(1,(-1,-1,0,1,0,-1)),(1,(-1,0,-1,-1,0,0)),(1,(-1,0,-1,-1,1,1)),(33,(-1,0,-1,0,0,0)),(36,(-1,0,-1,0,1,0)),(1,(-1,0,-1,1,1,0)),(142,(-1,0,0,-1,0,0)),(34,(-1,0,0,-1,0,1)),(149,(-1,0,0,-1,1,1)),(9,(-1,0,0,0,0,-1)),(1125,(-1,0,0,0,0,0)),(1031,(-1,0,0,0,1,0)),(-34,(-1,0,0,0,1,1)),(34,(-1,0,0,1,0,-1)),(114,(-1,0,0,1,1,0)),(1,(-1,0,1,-1,0,0))]
def typedRow16 : LPoly := [(1,(-1,0,1,-1,1,1)),(33,(-1,0,1,0,0,0)),(36,(-1,0,1,0,1,0)),(1,(-1,0,1,1,1,0)),(7,(-1,1,0,-1,1,1)),(91,(-1,1,0,0,1,0)),(-1,(-1,1,0,0,1,1)),(6,(-1,1,0,1,1,0)),(8,(-1,1,1,0,1,0)),(1,(0,-1,-1,-1,0,0)),(1,(0,-1,-1,-1,0,1)),(-1,(0,-1,-1,0,-1,0)),(169,(0,-1,-1,0,0,0)),(1,(0,-1,-1,1,0,-1)),(1,(0,-1,-1,1,0,0)),(6,(0,-1,0,-1,-1,0)),(23,(0,-1,0,-1,0,0)),(21,(0,-1,0,-1,0,1)),(-1,(0,-1,0,0,-1,-1)),(-22,(0,-1,0,0,-1,0))]
def typedRow17 : LPoly := [(1,(0,-1,0,0,0,-1)),(801,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(-1,(0,-1,0,1,-1,-1)),(21,(0,-1,0,1,0,-1)),(23,(0,-1,0,1,0,0)),(35,(0,0,-1,-1,0,0)),(41,(0,0,-1,-1,0,1)),(1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,0,-1)),(1865,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(1,(0,0,-1,0,1,0)),(41,(0,0,-1,1,0,-1)),(35,(0,0,-1,1,0,0)),(-27,(0,0,0,-1,-1,0)),(1164,(0,0,0,-1,0,0)),(1407,(0,0,0,-1,0,1)),(8,(0,0,0,-1,1,1)),(8,(0,0,0,0,-1,-1))]
def typedRow18 : LPoly := [(113,(0,0,0,0,-1,0)),(169,(0,0,0,0,0,-1)),(29119,(0,0,0,0,0,0)),(169,(0,0,0,0,0,1)),(113,(0,0,0,0,1,0)),(8,(0,0,0,0,1,1)),(8,(0,0,0,1,-1,-1)),(1407,(0,0,0,1,0,-1)),(1164,(0,0,0,1,0,0)),(-27,(0,0,0,1,1,0)),(35,(0,0,1,-1,0,0)),(41,(0,0,1,-1,0,1)),(1,(0,0,1,0,-1,0)),(1,(0,0,1,0,0,-1)),(1865,(0,0,1,0,0,0)),(1,(0,0,1,0,0,1)),(1,(0,0,1,0,1,0)),(41,(0,0,1,1,0,-1)),(35,(0,0,1,1,0,0)),(23,(0,1,0,-1,0,0))]
def typedRow19 : LPoly := [(21,(0,1,0,-1,0,1)),(-1,(0,1,0,-1,1,1)),(1,(0,1,0,0,0,-1)),(801,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(-22,(0,1,0,0,1,0)),(-1,(0,1,0,0,1,1)),(21,(0,1,0,1,0,-1)),(23,(0,1,0,1,0,0)),(6,(0,1,0,1,1,0)),(1,(0,1,1,-1,0,0)),(1,(0,1,1,-1,0,1)),(169,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0)),(1,(0,1,1,1,0,-1)),(1,(0,1,1,1,0,0)),(8,(1,-1,-1,0,-1,0)),(6,(1,-1,0,-1,-1,0)),(-1,(1,-1,0,0,-1,-1)),(91,(1,-1,0,0,-1,0))]
def typedRow20 : LPoly := [(7,(1,-1,0,1,-1,-1)),(1,(1,0,-1,-1,-1,0)),(36,(1,0,-1,0,-1,0)),(33,(1,0,-1,0,0,0)),(1,(1,0,-1,1,-1,-1)),(1,(1,0,-1,1,0,0)),(114,(1,0,0,-1,-1,0)),(34,(1,0,0,-1,0,1)),(-34,(1,0,0,0,-1,-1)),(1031,(1,0,0,0,-1,0)),(1125,(1,0,0,0,0,0)),(9,(1,0,0,0,0,1)),(149,(1,0,0,1,-1,-1)),(34,(1,0,0,1,0,-1)),(142,(1,0,0,1,0,0)),(1,(1,0,1,-1,-1,0)),(36,(1,0,1,0,-1,0)),(33,(1,0,1,0,0,0)),(1,(1,0,1,1,-1,-1)),(1,(1,0,1,1,0,0))]
def typedRow21 : LPoly := [(1,(1,1,0,-1,0,1)),(107,(1,1,0,0,0,0)),(1,(1,1,0,1,0,-1)),(7,(1,1,0,1,0,0)),(9,(1,1,1,0,0,0))]
def SixGap16Row8 : LPoly := ((typedRow15++(typedRow16++typedRow17))++((typedRow18++typedRow19)++(typedRow20++typedRow21)))
def typedRow22 : Residual := [(2814,(0,0,0,1,0,-1)),(1730,(1,0,0,0,-1,0)),(290,(1,0,0,1,-1,-1)),(2328,(0,0,0,-1,0,0)),(202,(0,0,0,0,0,-1)),(228,(1,0,0,-1,-1,0)),(2,(-1,0,-1,1,1,0)),(2,(0,0,-1,0,0,1)),(70,(0,0,-1,1,0,0)),(2,(-1,0,-1,-1,1,1)),(72,(-1,0,-1,0,1,0)),(82,(0,0,-1,-1,0,1)),(3730,(0,0,-1,0,0,0)),(82,(0,0,-1,1,0,-1)),(68,(1,0,-1,0,-1,0)),(2,(1,0,-1,1,-1,-1)),(70,(0,0,-1,-1,0,0)),(2,(0,0,-1,0,0,-1)),(2,(1,0,-1,-1,-1,0)),(2,(0,-1,0,0,0,1))]
def typedRow23 : Residual := [(46,(0,-1,0,1,0,0)),(42,(0,-1,0,-1,0,1)),(1602,(0,-1,0,0,0,0)),(42,(0,-1,0,1,0,-1)),(178,(1,-1,0,0,-1,0)),(14,(1,-1,0,1,-1,-1)),(42,(0,-1,0,-1,0,0)),(2,(0,-1,0,0,0,-1)),(12,(1,-1,0,-1,-1,0)),(2,(0,-1,-1,1,0,0)),(2,(0,-1,-1,-1,0,1)),(338,(0,-1,-1,0,0,0)),(2,(0,-1,-1,1,0,-1)),(16,(1,-1,-1,0,-1,0)),(2,(0,-1,-1,-1,0,0)),(66,(-1,0,1,0,0,0)),(2,(0,0,1,0,-1,0)),(2,(-1,0,1,-1,0,0)),(68,(-1,0,0,-1,0,1)),(2250,(-1,0,0,0,0,0))]
def typedRow24 : Residual := [(64,(-1,0,0,1,0,-1)),(226,(0,0,0,0,-1,0)),(16,(0,0,0,1,-1,-1)),(176,(-1,0,0,-1,0,0)),(18,(-1,0,0,0,0,-1)),(16,(0,0,0,0,-1,-1)),(66,(-1,0,-1,0,0,0)),(2,(0,0,-1,0,-1,0)),(2,(-1,0,-1,-1,0,0)),(2,(-1,-1,0,-1,0,1)),(122,(-1,-1,0,0,0,0)),(2,(-1,-1,0,1,0,-1)),(10,(-1,-1,0,-1,0,0)),(12,(0,-1,0,-1,-1,0)),(18,(-1,-1,-1,0,0,0))]
def SixGap16CertRow8 : CertRow := ([(68,(1,0,0,0,-1,0),(0,0,0,0,0,-1)),(2,(1,0,0,1,-1,-1),(0,-1,0,-1,0,0)),(54,(1,0,0,0,-1,0),(-1,0,0,-1,0,0)),(44,(1,0,0,0,-1,0),(-1,-1,0,0,0,0)),(2,(1,-1,0,0,-1,0),(-1,0,0,1,0,-1)),(2,(1,0,0,1,-1,-1),(-1,-1,0,-1,0,0)),(2,(1,0,-1,0,-1,0),(-1,-1,0,0,0,0))],(typedRow22++(typedRow23++typedRow24)))
def typedRow25 : LPoly := [(9,(-1,-1,-1,0,0,0)),(7,(-1,-1,0,-1,0,0)),(1,(-1,-1,0,-1,0,1)),(107,(-1,-1,0,0,0,0)),(1,(-1,-1,0,1,0,-1)),(1,(-1,0,-1,-1,0,0)),(1,(-1,0,-1,-1,1,1)),(33,(-1,0,-1,0,0,0)),(36,(-1,0,-1,0,1,0)),(1,(-1,0,-1,1,1,0)),(142,(-1,0,0,-1,0,0)),(34,(-1,0,0,-1,0,1)),(149,(-1,0,0,-1,1,1)),(9,(-1,0,0,0,0,-1)),(1125,(-1,0,0,0,0,0)),(1031,(-1,0,0,0,1,0)),(-34,(-1,0,0,0,1,1)),(34,(-1,0,0,1,0,-1)),(114,(-1,0,0,1,1,0)),(1,(-1,0,1,-1,0,0))]
def typedRow26 : LPoly := [(1,(-1,0,1,-1,1,1)),(33,(-1,0,1,0,0,0)),(36,(-1,0,1,0,1,0)),(1,(-1,0,1,1,1,0)),(7,(-1,1,0,-1,1,1)),(91,(-1,1,0,0,1,0)),(-1,(-1,1,0,0,1,1)),(6,(-1,1,0,1,1,0)),(8,(-1,1,1,0,1,0)),(1,(0,-1,-1,-1,0,0)),(1,(0,-1,-1,-1,0,1))]
def SixPartition16R8PLLRaw : LPoly := (typedRow25++typedRow26)
def typedRow27 : LPoly := [(1,(0,1,1,1,0,-1)),(1,(0,1,1,1,0,0)),(8,(1,-1,-1,0,-1,0)),(6,(1,-1,0,-1,-1,0)),(-1,(1,-1,0,0,-1,-1)),(91,(1,-1,0,0,-1,0)),(7,(1,-1,0,1,-1,-1)),(1,(1,0,-1,-1,-1,0)),(36,(1,0,-1,0,-1,0)),(33,(1,0,-1,0,0,0)),(1,(1,0,-1,1,-1,-1)),(1,(1,0,-1,1,0,0)),(114,(1,0,0,-1,-1,0)),(34,(1,0,0,-1,0,1)),(-34,(1,0,0,0,-1,-1)),(1031,(1,0,0,0,-1,0)),(1125,(1,0,0,0,0,0)),(9,(1,0,0,0,0,1)),(149,(1,0,0,1,-1,-1)),(34,(1,0,0,1,0,-1))]
def typedRow28 : LPoly := [(142,(1,0,0,1,0,0)),(1,(1,0,1,-1,-1,0)),(36,(1,0,1,0,-1,0)),(33,(1,0,1,0,0,0)),(1,(1,0,1,1,-1,-1)),(1,(1,0,1,1,0,0)),(1,(1,1,0,-1,0,1)),(107,(1,1,0,0,0,0)),(1,(1,1,0,1,0,-1)),(7,(1,1,0,1,0,0)),(9,(1,1,1,0,0,0))]
def SixPartition16R8PLLVal : LPoly := (typedRow27++typedRow28)

def typedRow29 : LPoly := [(-1,(0,-1,-1,0,-1,0)),(169,(0,-1,-1,0,0,0)),(1,(0,-1,-1,1,0,-1)),(1,(0,-1,-1,1,0,0)),(6,(0,-1,0,-1,-1,0)),(23,(0,-1,0,-1,0,0)),(21,(0,-1,0,-1,0,1)),(-1,(0,-1,0,0,-1,-1)),(-22,(0,-1,0,0,-1,0)),(1,(0,-1,0,0,0,-1)),(801,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(-1,(0,-1,0,1,-1,-1)),(21,(0,-1,0,1,0,-1)),(23,(0,-1,0,1,0,0)),(35,(0,0,-1,-1,0,0)),(41,(0,0,-1,-1,0,1)),(1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,0,-1)),(1865,(0,0,-1,0,0,0))]
def typedRow30 : LPoly := [(1,(0,0,-1,0,0,1)),(1,(0,0,-1,0,1,0)),(41,(0,0,-1,1,0,-1)),(35,(0,0,-1,1,0,0)),(-27,(0,0,0,-1,-1,0)),(1164,(0,0,0,-1,0,0)),(1407,(0,0,0,-1,0,1)),(8,(0,0,0,-1,1,1)),(8,(0,0,0,0,-1,-1)),(113,(0,0,0,0,-1,0)),(169,(0,0,0,0,0,-1))]
def SixPartition16R8PLRRaw : LPoly := (typedRow29++typedRow30)
def typedRow31 : LPoly := [(169,(0,0,0,0,0,1)),(113,(0,0,0,0,1,0)),(8,(0,0,0,0,1,1)),(8,(0,0,0,1,-1,-1)),(1407,(0,0,0,1,0,-1)),(1164,(0,0,0,1,0,0)),(-27,(0,0,0,1,1,0)),(35,(0,0,1,-1,0,0)),(41,(0,0,1,-1,0,1)),(1,(0,0,1,0,-1,0)),(1,(0,0,1,0,0,-1)),(1865,(0,0,1,0,0,0)),(1,(0,0,1,0,0,1)),(1,(0,0,1,0,1,0)),(41,(0,0,1,1,0,-1)),(35,(0,0,1,1,0,0)),(23,(0,1,0,-1,0,0)),(21,(0,1,0,-1,0,1)),(-1,(0,1,0,-1,1,1)),(1,(0,1,0,0,0,-1))]
def typedRow32 : LPoly := [(801,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(-22,(0,1,0,0,1,0)),(-1,(0,1,0,0,1,1)),(21,(0,1,0,1,0,-1)),(23,(0,1,0,1,0,0)),(6,(0,1,0,1,1,0)),(1,(0,1,1,-1,0,0)),(1,(0,1,1,-1,0,1)),(169,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0))]
def SixPartition16R8PLRVal : LPoly := (typedRow31++typedRow32)

def SixPartition16R8PLRaw : LPoly := SixPartition16R8PLLRaw++SixPartition16R8PLRRaw
def typedRow33 : LPoly := [(169,(0,0,0,0,0,1)),(113,(0,0,0,0,1,0)),(8,(0,0,0,0,1,1)),(8,(0,0,0,1,-1,-1)),(1407,(0,0,0,1,0,-1)),(1164,(0,0,0,1,0,0)),(-27,(0,0,0,1,1,0)),(35,(0,0,1,-1,0,0)),(41,(0,0,1,-1,0,1)),(1,(0,0,1,0,-1,0)),(1,(0,0,1,0,0,-1)),(1865,(0,0,1,0,0,0)),(1,(0,0,1,0,0,1)),(1,(0,0,1,0,1,0)),(41,(0,0,1,1,0,-1)),(35,(0,0,1,1,0,0)),(23,(0,1,0,-1,0,0)),(21,(0,1,0,-1,0,1)),(-1,(0,1,0,-1,1,1)),(1,(0,1,0,0,0,-1))]
def typedRow34 : LPoly := [(801,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(-22,(0,1,0,0,1,0)),(-1,(0,1,0,0,1,1)),(21,(0,1,0,1,0,-1)),(23,(0,1,0,1,0,0)),(6,(0,1,0,1,1,0)),(1,(0,1,1,-1,0,0)),(1,(0,1,1,-1,0,1)),(169,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0)),(1,(0,1,1,1,0,-1)),(1,(0,1,1,1,0,0)),(8,(1,-1,-1,0,-1,0)),(6,(1,-1,0,-1,-1,0)),(-1,(1,-1,0,0,-1,-1)),(91,(1,-1,0,0,-1,0)),(7,(1,-1,0,1,-1,-1)),(1,(1,0,-1,-1,-1,0)),(36,(1,0,-1,0,-1,0))]
def typedRow35 : LPoly := [(33,(1,0,-1,0,0,0)),(1,(1,0,-1,1,-1,-1)),(1,(1,0,-1,1,0,0)),(114,(1,0,0,-1,-1,0)),(34,(1,0,0,-1,0,1)),(-34,(1,0,0,0,-1,-1)),(1031,(1,0,0,0,-1,0)),(1125,(1,0,0,0,0,0)),(9,(1,0,0,0,0,1)),(149,(1,0,0,1,-1,-1)),(34,(1,0,0,1,0,-1)),(142,(1,0,0,1,0,0)),(1,(1,0,1,-1,-1,0)),(36,(1,0,1,0,-1,0)),(33,(1,0,1,0,0,0)),(1,(1,0,1,1,-1,-1)),(1,(1,0,1,1,0,0)),(1,(1,1,0,-1,0,1)),(107,(1,1,0,0,0,0)),(1,(1,1,0,1,0,-1))]
def typedRow36 : LPoly := [(7,(1,1,0,1,0,0)),(9,(1,1,1,0,0,0))]
def SixPartition16R8PLVal : LPoly := ((typedRow33++typedRow34)++(typedRow35++typedRow36))

def typedRow37 : LPoly := [(29119,(0,0,0,0,0,0)),(169,(0,0,0,0,0,1)),(113,(0,0,0,0,1,0)),(8,(0,0,0,0,1,1)),(8,(0,0,0,1,-1,-1)),(1407,(0,0,0,1,0,-1)),(1164,(0,0,0,1,0,0)),(-27,(0,0,0,1,1,0)),(35,(0,0,1,-1,0,0)),(41,(0,0,1,-1,0,1)),(1,(0,0,1,0,-1,0)),(1,(0,0,1,0,0,-1)),(1865,(0,0,1,0,0,0)),(1,(0,0,1,0,0,1)),(1,(0,0,1,0,1,0)),(41,(0,0,1,1,0,-1)),(35,(0,0,1,1,0,0)),(23,(0,1,0,-1,0,0)),(21,(0,1,0,-1,0,1)),(-1,(0,1,0,-1,1,1))]
def typedRow38 : LPoly := [(1,(0,1,0,0,0,-1)),(801,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(-22,(0,1,0,0,1,0)),(-1,(0,1,0,0,1,1)),(21,(0,1,0,1,0,-1)),(23,(0,1,0,1,0,0)),(6,(0,1,0,1,1,0)),(1,(0,1,1,-1,0,0)),(1,(0,1,1,-1,0,1)),(169,(0,1,1,0,0,0))]
def SixPartition16R8PRLRaw : LPoly := (typedRow37++typedRow38)
def typedRow39 : LPoly := [(169,(0,0,0,0,0,1)),(113,(0,0,0,0,1,0)),(8,(0,0,0,0,1,1)),(8,(0,0,0,1,-1,-1)),(1407,(0,0,0,1,0,-1)),(1164,(0,0,0,1,0,0)),(-27,(0,0,0,1,1,0)),(35,(0,0,1,-1,0,0)),(41,(0,0,1,-1,0,1)),(1,(0,0,1,0,-1,0)),(1,(0,0,1,0,0,-1)),(1865,(0,0,1,0,0,0)),(1,(0,0,1,0,0,1)),(1,(0,0,1,0,1,0)),(41,(0,0,1,1,0,-1)),(35,(0,0,1,1,0,0)),(23,(0,1,0,-1,0,0)),(21,(0,1,0,-1,0,1)),(-1,(0,1,0,-1,1,1)),(1,(0,1,0,0,0,-1))]
def typedRow40 : LPoly := [(801,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(-22,(0,1,0,0,1,0)),(-1,(0,1,0,0,1,1)),(21,(0,1,0,1,0,-1)),(23,(0,1,0,1,0,0)),(6,(0,1,0,1,1,0)),(1,(0,1,1,-1,0,0)),(1,(0,1,1,-1,0,1)),(169,(0,1,1,0,0,0))]
def SixPartition16R8PRLVal : LPoly := (typedRow39++typedRow40)

def typedRow41 : LPoly := [(-1,(0,1,1,0,1,0)),(1,(0,1,1,1,0,-1)),(1,(0,1,1,1,0,0)),(8,(1,-1,-1,0,-1,0)),(6,(1,-1,0,-1,-1,0)),(-1,(1,-1,0,0,-1,-1)),(91,(1,-1,0,0,-1,0)),(7,(1,-1,0,1,-1,-1)),(1,(1,0,-1,-1,-1,0)),(36,(1,0,-1,0,-1,0)),(33,(1,0,-1,0,0,0)),(1,(1,0,-1,1,-1,-1)),(1,(1,0,-1,1,0,0)),(114,(1,0,0,-1,-1,0)),(34,(1,0,0,-1,0,1)),(-34,(1,0,0,0,-1,-1)),(1031,(1,0,0,0,-1,0)),(1125,(1,0,0,0,0,0)),(9,(1,0,0,0,0,1)),(149,(1,0,0,1,-1,-1))]
def typedRow42 : LPoly := [(34,(1,0,0,1,0,-1)),(142,(1,0,0,1,0,0)),(1,(1,0,1,-1,-1,0)),(36,(1,0,1,0,-1,0)),(33,(1,0,1,0,0,0)),(1,(1,0,1,1,-1,-1)),(1,(1,0,1,1,0,0)),(1,(1,1,0,-1,0,1)),(107,(1,1,0,0,0,0)),(1,(1,1,0,1,0,-1)),(7,(1,1,0,1,0,0)),(9,(1,1,1,0,0,0))]
def SixPartition16R8PRRRaw : LPoly := (typedRow41++typedRow42)
def typedRow43 : LPoly := [(-1,(0,1,1,0,1,0)),(1,(0,1,1,1,0,-1)),(1,(0,1,1,1,0,0)),(8,(1,-1,-1,0,-1,0)),(6,(1,-1,0,-1,-1,0)),(-1,(1,-1,0,0,-1,-1)),(91,(1,-1,0,0,-1,0)),(7,(1,-1,0,1,-1,-1)),(1,(1,0,-1,-1,-1,0)),(36,(1,0,-1,0,-1,0)),(33,(1,0,-1,0,0,0)),(1,(1,0,-1,1,-1,-1)),(1,(1,0,-1,1,0,0)),(114,(1,0,0,-1,-1,0)),(34,(1,0,0,-1,0,1)),(-34,(1,0,0,0,-1,-1)),(1031,(1,0,0,0,-1,0)),(1125,(1,0,0,0,0,0)),(9,(1,0,0,0,0,1)),(149,(1,0,0,1,-1,-1))]
def typedRow44 : LPoly := [(34,(1,0,0,1,0,-1)),(142,(1,0,0,1,0,0)),(1,(1,0,1,-1,-1,0)),(36,(1,0,1,0,-1,0)),(33,(1,0,1,0,0,0)),(1,(1,0,1,1,-1,-1)),(1,(1,0,1,1,0,0)),(1,(1,1,0,-1,0,1)),(107,(1,1,0,0,0,0)),(1,(1,1,0,1,0,-1)),(7,(1,1,0,1,0,0)),(9,(1,1,1,0,0,0))]
def SixPartition16R8PRRVal : LPoly := (typedRow43++typedRow44)

def SixPartition16R8PRRaw : LPoly := SixPartition16R8PRLRaw++SixPartition16R8PRRRaw
def typedRow45 : LPoly := [(169,(0,0,0,0,0,1)),(113,(0,0,0,0,1,0)),(8,(0,0,0,0,1,1)),(8,(0,0,0,1,-1,-1)),(1407,(0,0,0,1,0,-1)),(1164,(0,0,0,1,0,0)),(-27,(0,0,0,1,1,0)),(35,(0,0,1,-1,0,0)),(41,(0,0,1,-1,0,1)),(1,(0,0,1,0,-1,0)),(1,(0,0,1,0,0,-1)),(1865,(0,0,1,0,0,0)),(1,(0,0,1,0,0,1)),(1,(0,0,1,0,1,0)),(41,(0,0,1,1,0,-1)),(35,(0,0,1,1,0,0)),(23,(0,1,0,-1,0,0)),(21,(0,1,0,-1,0,1)),(-1,(0,1,0,-1,1,1)),(1,(0,1,0,0,0,-1))]
def typedRow46 : LPoly := [(801,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(-22,(0,1,0,0,1,0)),(-1,(0,1,0,0,1,1)),(21,(0,1,0,1,0,-1)),(23,(0,1,0,1,0,0)),(6,(0,1,0,1,1,0)),(1,(0,1,1,-1,0,0)),(1,(0,1,1,-1,0,1)),(169,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0)),(1,(0,1,1,1,0,-1)),(1,(0,1,1,1,0,0)),(8,(1,-1,-1,0,-1,0)),(6,(1,-1,0,-1,-1,0)),(-1,(1,-1,0,0,-1,-1)),(91,(1,-1,0,0,-1,0)),(7,(1,-1,0,1,-1,-1)),(1,(1,0,-1,-1,-1,0)),(36,(1,0,-1,0,-1,0))]
def typedRow47 : LPoly := [(33,(1,0,-1,0,0,0)),(1,(1,0,-1,1,-1,-1)),(1,(1,0,-1,1,0,0)),(114,(1,0,0,-1,-1,0)),(34,(1,0,0,-1,0,1)),(-34,(1,0,0,0,-1,-1)),(1031,(1,0,0,0,-1,0)),(1125,(1,0,0,0,0,0)),(9,(1,0,0,0,0,1)),(149,(1,0,0,1,-1,-1)),(34,(1,0,0,1,0,-1)),(142,(1,0,0,1,0,0)),(1,(1,0,1,-1,-1,0)),(36,(1,0,1,0,-1,0)),(33,(1,0,1,0,0,0)),(1,(1,0,1,1,-1,-1)),(1,(1,0,1,1,0,0)),(1,(1,1,0,-1,0,1)),(107,(1,1,0,0,0,0)),(1,(1,1,0,1,0,-1))]
def typedRow48 : LPoly := [(7,(1,1,0,1,0,0)),(9,(1,1,1,0,0,0))]
def SixPartition16R8PRVal : LPoly := ((typedRow45++typedRow46)++(typedRow47++typedRow48))

def SixPartition16R8PRaw : LPoly := SixPartition16R8PLRaw++SixPartition16R8PRRaw
def typedRow49 : LPoly := [(338,(0,0,0,0,0,1)),(226,(0,0,0,0,1,0)),(16,(0,0,0,0,1,1)),(16,(0,0,0,1,-1,-1)),(2814,(0,0,0,1,0,-1)),(2328,(0,0,0,1,0,0)),(-54,(0,0,0,1,1,0)),(70,(0,0,1,-1,0,0)),(82,(0,0,1,-1,0,1)),(2,(0,0,1,0,-1,0)),(2,(0,0,1,0,0,-1)),(3730,(0,0,1,0,0,0)),(2,(0,0,1,0,0,1)),(2,(0,0,1,0,1,0)),(82,(0,0,1,1,0,-1)),(70,(0,0,1,1,0,0)),(46,(0,1,0,-1,0,0)),(42,(0,1,0,-1,0,1)),(-2,(0,1,0,-1,1,1)),(2,(0,1,0,0,0,-1))]
def typedRow50 : LPoly := [(1602,(0,1,0,0,0,0)),(2,(0,1,0,0,0,1)),(-44,(0,1,0,0,1,0)),(-2,(0,1,0,0,1,1)),(42,(0,1,0,1,0,-1)),(46,(0,1,0,1,0,0)),(12,(0,1,0,1,1,0)),(2,(0,1,1,-1,0,0)),(2,(0,1,1,-1,0,1)),(338,(0,1,1,0,0,0)),(-2,(0,1,1,0,1,0)),(2,(0,1,1,1,0,-1)),(2,(0,1,1,1,0,0)),(16,(1,-1,-1,0,-1,0)),(12,(1,-1,0,-1,-1,0)),(-2,(1,-1,0,0,-1,-1)),(182,(1,-1,0,0,-1,0)),(14,(1,-1,0,1,-1,-1)),(2,(1,0,-1,-1,-1,0)),(72,(1,0,-1,0,-1,0))]
def typedRow51 : LPoly := [(66,(1,0,-1,0,0,0)),(2,(1,0,-1,1,-1,-1)),(2,(1,0,-1,1,0,0)),(228,(1,0,0,-1,-1,0)),(68,(1,0,0,-1,0,1)),(-68,(1,0,0,0,-1,-1)),(2062,(1,0,0,0,-1,0)),(2250,(1,0,0,0,0,0)),(18,(1,0,0,0,0,1)),(298,(1,0,0,1,-1,-1)),(68,(1,0,0,1,0,-1)),(284,(1,0,0,1,0,0)),(2,(1,0,1,-1,-1,0)),(72,(1,0,1,0,-1,0)),(66,(1,0,1,0,0,0)),(2,(1,0,1,1,-1,-1)),(2,(1,0,1,1,0,0)),(2,(1,1,0,-1,0,1)),(214,(1,1,0,0,0,0)),(2,(1,1,0,1,0,-1))]
def typedRow52 : LPoly := [(14,(1,1,0,1,0,0)),(18,(1,1,1,0,0,0))]
def SixPartition16R8PVal : LPoly := ((typedRow49++typedRow50)++(typedRow51++typedRow52))

def SixPartition16R8QLLRaw : LPoly := [(136,(1,0,0,0,-1,0)),(136,(0,0,0,0,0,-1)),(-68,(1,0,0,0,-1,-1)),(4,(1,0,0,1,-1,-1)),(4,(0,-1,0,-1,0,0)),(-2,(1,-1,0,0,-1,-1)),(108,(1,0,0,0,-1,0)),(108,(-1,0,0,-1,0,0)),(-54,(0,0,0,-1,-1,0)),(88,(1,0,0,0,-1,0)),(88,(-1,-1,0,0,0,0)),(-44,(0,-1,0,0,-1,0)),(4,(1,-1,0,0,-1,0)),(4,(-1,0,0,1,0,-1)),(-2,(0,-1,0,1,-1,-1)),(4,(1,0,0,1,-1,-1)),(4,(-1,-1,0,-1,0,0)),(-2,(0,-1,0,0,-1,-1)),(4,(1,0,-1,0,-1,0))]
def SixPartition16R8QLLVal : LPoly := [(136,(0,0,0,0,0,1)),(-54,(0,0,0,1,1,0)),(-2,(0,1,0,-1,1,1)),(-44,(0,1,0,0,1,0)),(-2,(0,1,0,0,1,1)),(4,(0,1,0,1,0,0)),(-2,(1,-1,0,0,-1,-1)),(4,(1,-1,0,0,-1,0)),(4,(1,0,-1,0,-1,0)),(4,(1,0,0,-1,0,1)),(-68,(1,0,0,0,-1,-1)),(332,(1,0,0,0,-1,0)),(8,(1,0,0,1,-1,-1)),(108,(1,0,0,1,0,0)),(88,(1,1,0,0,0,0)),(4,(1,1,0,1,0,0))]

def SixPartition16R8QLRRaw : LPoly := [(4,(-1,-1,0,0,0,0)),(-2,(0,-1,-1,0,-1,0)),(2814,(0,0,0,1,0,-1)),(1730,(1,0,0,0,-1,0)),(290,(1,0,0,1,-1,-1)),(2328,(0,0,0,-1,0,0)),(202,(0,0,0,0,0,-1)),(228,(1,0,0,-1,-1,0)),(2,(-1,0,-1,1,1,0)),(2,(0,0,-1,0,0,1)),(70,(0,0,-1,1,0,0)),(2,(-1,0,-1,-1,1,1)),(72,(-1,0,-1,0,1,0)),(82,(0,0,-1,-1,0,1)),(3730,(0,0,-1,0,0,0)),(82,(0,0,-1,1,0,-1)),(68,(1,0,-1,0,-1,0)),(2,(1,0,-1,1,-1,-1)),(70,(0,0,-1,-1,0,0))]
def SixPartition16R8QLRVal : LPoly := [(202,(0,0,0,0,0,1)),(2814,(0,0,0,1,0,-1)),(2328,(0,0,0,1,0,0)),(70,(0,0,1,-1,0,0)),(82,(0,0,1,-1,0,1)),(2,(0,0,1,0,0,-1)),(3730,(0,0,1,0,0,0)),(82,(0,0,1,1,0,-1)),(70,(0,0,1,1,0,0)),(-2,(0,1,1,0,1,0)),(68,(1,0,-1,0,-1,0)),(2,(1,0,-1,1,-1,-1)),(228,(1,0,0,-1,-1,0)),(1730,(1,0,0,0,-1,0)),(290,(1,0,0,1,-1,-1)),(2,(1,0,1,-1,-1,0)),(72,(1,0,1,0,-1,0)),(2,(1,0,1,1,-1,-1)),(4,(1,1,0,0,0,0))]

def SixPartition16R8QLRaw : LPoly := SixPartition16R8QLLRaw++SixPartition16R8QLRRaw
def typedRow53 : LPoly := [(338,(0,0,0,0,0,1)),(2814,(0,0,0,1,0,-1)),(2328,(0,0,0,1,0,0)),(-54,(0,0,0,1,1,0)),(70,(0,0,1,-1,0,0)),(82,(0,0,1,-1,0,1)),(2,(0,0,1,0,0,-1)),(3730,(0,0,1,0,0,0)),(82,(0,0,1,1,0,-1)),(70,(0,0,1,1,0,0)),(-2,(0,1,0,-1,1,1)),(-44,(0,1,0,0,1,0)),(-2,(0,1,0,0,1,1)),(4,(0,1,0,1,0,0)),(-2,(0,1,1,0,1,0)),(-2,(1,-1,0,0,-1,-1)),(4,(1,-1,0,0,-1,0)),(72,(1,0,-1,0,-1,0)),(2,(1,0,-1,1,-1,-1)),(228,(1,0,0,-1,-1,0))]
def typedRow54 : LPoly := [(4,(1,0,0,-1,0,1)),(-68,(1,0,0,0,-1,-1)),(2062,(1,0,0,0,-1,0)),(298,(1,0,0,1,-1,-1)),(108,(1,0,0,1,0,0)),(2,(1,0,1,-1,-1,0)),(72,(1,0,1,0,-1,0)),(2,(1,0,1,1,-1,-1)),(92,(1,1,0,0,0,0)),(4,(1,1,0,1,0,0))]
def SixPartition16R8QLVal : LPoly := (typedRow53++typedRow54)

def SixPartition16R8QRLRaw : LPoly := [(2,(0,0,-1,0,0,-1)),(2,(1,0,-1,-1,-1,0)),(2,(0,-1,0,0,0,1)),(46,(0,-1,0,1,0,0)),(42,(0,-1,0,-1,0,1)),(1602,(0,-1,0,0,0,0)),(42,(0,-1,0,1,0,-1)),(178,(1,-1,0,0,-1,0)),(14,(1,-1,0,1,-1,-1)),(42,(0,-1,0,-1,0,0)),(2,(0,-1,0,0,0,-1)),(12,(1,-1,0,-1,-1,0)),(2,(0,-1,-1,1,0,0)),(2,(0,-1,-1,-1,0,1)),(338,(0,-1,-1,0,0,0)),(2,(0,-1,-1,1,0,-1)),(16,(1,-1,-1,0,-1,0)),(2,(0,-1,-1,-1,0,0)),(66,(-1,0,1,0,0,0))]
def SixPartition16R8QRLVal : LPoly := [(2,(0,0,1,0,0,1)),(46,(0,1,0,-1,0,0)),(42,(0,1,0,-1,0,1)),(2,(0,1,0,0,0,-1)),(1602,(0,1,0,0,0,0)),(2,(0,1,0,0,0,1)),(42,(0,1,0,1,0,-1)),(42,(0,1,0,1,0,0)),(2,(0,1,1,-1,0,0)),(2,(0,1,1,-1,0,1)),(338,(0,1,1,0,0,0)),(2,(0,1,1,1,0,-1)),(2,(0,1,1,1,0,0)),(16,(1,-1,-1,0,-1,0)),(12,(1,-1,0,-1,-1,0)),(178,(1,-1,0,0,-1,0)),(14,(1,-1,0,1,-1,-1)),(2,(1,0,-1,-1,-1,0)),(66,(1,0,-1,0,0,0))]

def SixPartition16R8QRRRaw : LPoly := [(2,(0,0,1,0,-1,0)),(2,(-1,0,1,-1,0,0)),(68,(-1,0,0,-1,0,1)),(2250,(-1,0,0,0,0,0)),(64,(-1,0,0,1,0,-1)),(226,(0,0,0,0,-1,0)),(16,(0,0,0,1,-1,-1)),(176,(-1,0,0,-1,0,0)),(18,(-1,0,0,0,0,-1)),(16,(0,0,0,0,-1,-1)),(66,(-1,0,-1,0,0,0)),(2,(0,0,-1,0,-1,0)),(2,(-1,0,-1,-1,0,0)),(2,(-1,-1,0,-1,0,1)),(122,(-1,-1,0,0,0,0)),(2,(-1,-1,0,1,0,-1)),(10,(-1,-1,0,-1,0,0)),(12,(0,-1,0,-1,-1,0)),(18,(-1,-1,-1,0,0,0))]
def SixPartition16R8QRRVal : LPoly := [(226,(0,0,0,0,1,0)),(16,(0,0,0,0,1,1)),(16,(0,0,0,1,-1,-1)),(2,(0,0,1,0,-1,0)),(2,(0,0,1,0,1,0)),(12,(0,1,0,1,1,0)),(2,(1,0,-1,1,0,0)),(64,(1,0,0,-1,0,1)),(2250,(1,0,0,0,0,0)),(18,(1,0,0,0,0,1)),(68,(1,0,0,1,0,-1)),(176,(1,0,0,1,0,0)),(66,(1,0,1,0,0,0)),(2,(1,0,1,1,0,0)),(2,(1,1,0,-1,0,1)),(122,(1,1,0,0,0,0)),(2,(1,1,0,1,0,-1)),(10,(1,1,0,1,0,0)),(18,(1,1,1,0,0,0))]

def SixPartition16R8QRRaw : LPoly := SixPartition16R8QRLRaw++SixPartition16R8QRRRaw
def typedRow55 : LPoly := [(226,(0,0,0,0,1,0)),(16,(0,0,0,0,1,1)),(16,(0,0,0,1,-1,-1)),(2,(0,0,1,0,-1,0)),(2,(0,0,1,0,0,1)),(2,(0,0,1,0,1,0)),(46,(0,1,0,-1,0,0)),(42,(0,1,0,-1,0,1)),(2,(0,1,0,0,0,-1)),(1602,(0,1,0,0,0,0)),(2,(0,1,0,0,0,1)),(42,(0,1,0,1,0,-1)),(42,(0,1,0,1,0,0)),(12,(0,1,0,1,1,0)),(2,(0,1,1,-1,0,0)),(2,(0,1,1,-1,0,1)),(338,(0,1,1,0,0,0)),(2,(0,1,1,1,0,-1)),(2,(0,1,1,1,0,0)),(16,(1,-1,-1,0,-1,0))]
def typedRow56 : LPoly := [(12,(1,-1,0,-1,-1,0)),(178,(1,-1,0,0,-1,0)),(14,(1,-1,0,1,-1,-1)),(2,(1,0,-1,-1,-1,0)),(66,(1,0,-1,0,0,0)),(2,(1,0,-1,1,0,0)),(64,(1,0,0,-1,0,1)),(2250,(1,0,0,0,0,0)),(18,(1,0,0,0,0,1)),(68,(1,0,0,1,0,-1)),(176,(1,0,0,1,0,0)),(66,(1,0,1,0,0,0)),(2,(1,0,1,1,0,0)),(2,(1,1,0,-1,0,1)),(122,(1,1,0,0,0,0)),(2,(1,1,0,1,0,-1)),(10,(1,1,0,1,0,0)),(18,(1,1,1,0,0,0))]
def SixPartition16R8QRVal : LPoly := (typedRow55++typedRow56)

def SixPartition16R8QRaw : LPoly := SixPartition16R8QLRaw++SixPartition16R8QRRaw
def typedRow57 : LPoly := [(338,(0,0,0,0,0,1)),(226,(0,0,0,0,1,0)),(16,(0,0,0,0,1,1)),(16,(0,0,0,1,-1,-1)),(2814,(0,0,0,1,0,-1)),(2328,(0,0,0,1,0,0)),(-54,(0,0,0,1,1,0)),(70,(0,0,1,-1,0,0)),(82,(0,0,1,-1,0,1)),(2,(0,0,1,0,-1,0)),(2,(0,0,1,0,0,-1)),(3730,(0,0,1,0,0,0)),(2,(0,0,1,0,0,1)),(2,(0,0,1,0,1,0)),(82,(0,0,1,1,0,-1)),(70,(0,0,1,1,0,0)),(46,(0,1,0,-1,0,0)),(42,(0,1,0,-1,0,1)),(-2,(0,1,0,-1,1,1)),(2,(0,1,0,0,0,-1))]
def typedRow58 : LPoly := [(1602,(0,1,0,0,0,0)),(2,(0,1,0,0,0,1)),(-44,(0,1,0,0,1,0)),(-2,(0,1,0,0,1,1)),(42,(0,1,0,1,0,-1)),(46,(0,1,0,1,0,0)),(12,(0,1,0,1,1,0)),(2,(0,1,1,-1,0,0)),(2,(0,1,1,-1,0,1)),(338,(0,1,1,0,0,0)),(-2,(0,1,1,0,1,0)),(2,(0,1,1,1,0,-1)),(2,(0,1,1,1,0,0)),(16,(1,-1,-1,0,-1,0)),(12,(1,-1,0,-1,-1,0)),(-2,(1,-1,0,0,-1,-1)),(182,(1,-1,0,0,-1,0)),(14,(1,-1,0,1,-1,-1)),(2,(1,0,-1,-1,-1,0)),(72,(1,0,-1,0,-1,0))]
def typedRow59 : LPoly := [(66,(1,0,-1,0,0,0)),(2,(1,0,-1,1,-1,-1)),(2,(1,0,-1,1,0,0)),(228,(1,0,0,-1,-1,0)),(68,(1,0,0,-1,0,1)),(-68,(1,0,0,0,-1,-1)),(2062,(1,0,0,0,-1,0)),(2250,(1,0,0,0,0,0)),(18,(1,0,0,0,0,1)),(298,(1,0,0,1,-1,-1)),(68,(1,0,0,1,0,-1)),(284,(1,0,0,1,0,0)),(2,(1,0,1,-1,-1,0)),(72,(1,0,1,0,-1,0)),(66,(1,0,1,0,0,0)),(2,(1,0,1,1,-1,-1)),(2,(1,0,1,1,0,0)),(2,(1,1,0,-1,0,1)),(214,(1,1,0,0,0,0)),(2,(1,1,0,1,0,-1))]
def typedRow60 : LPoly := [(14,(1,1,0,1,0,0)),(18,(1,1,1,0,0,0))]
def SixPartition16R8QVal : LPoly := ((typedRow57++typedRow58)++(typedRow59++typedRow60))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R8PLLEq : normGapFuel 123 SixPartition16R8PLLRaw = SixPartition16R8PLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R8PLREq : normGapFuel 123 SixPartition16R8PLRRaw = SixPartition16R8PLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R8PLEq : normGapFuel 124 SixPartition16R8PLRaw = SixPartition16R8PLVal := by
  change addLP (normGapFuel 123 SixPartition16R8PLLRaw) (normGapFuel 123 SixPartition16R8PLRRaw) = SixPartition16R8PLVal
  rw [SixPartition16R8PLLEq,SixPartition16R8PLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R8PRLEq : normGapFuel 123 SixPartition16R8PRLRaw = SixPartition16R8PRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R8PRREq : normGapFuel 123 SixPartition16R8PRRRaw = SixPartition16R8PRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R8PREq : normGapFuel 124 SixPartition16R8PRRaw = SixPartition16R8PRVal := by
  change addLP (normGapFuel 123 SixPartition16R8PRLRaw) (normGapFuel 123 SixPartition16R8PRRRaw) = SixPartition16R8PRVal
  rw [SixPartition16R8PRLEq,SixPartition16R8PRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R8PEq : normGapFuel 125 SixPartition16R8PRaw = SixPartition16R8PVal := by
  change addLP (normGapFuel 124 SixPartition16R8PLRaw) (normGapFuel 124 SixPartition16R8PRRaw) = SixPartition16R8PVal
  rw [SixPartition16R8PLEq,SixPartition16R8PREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R8QLLEq : normGapFuel 74 SixPartition16R8QLLRaw = SixPartition16R8QLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R8QLREq : normGapFuel 74 SixPartition16R8QLRRaw = SixPartition16R8QLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R8QLEq : normGapFuel 75 SixPartition16R8QLRaw = SixPartition16R8QLVal := by
  change addLP (normGapFuel 74 SixPartition16R8QLLRaw) (normGapFuel 74 SixPartition16R8QLRRaw) = SixPartition16R8QLVal
  rw [SixPartition16R8QLLEq,SixPartition16R8QLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R8QRLEq : normGapFuel 74 SixPartition16R8QRLRaw = SixPartition16R8QRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R8QRREq : normGapFuel 74 SixPartition16R8QRRRaw = SixPartition16R8QRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R8QREq : normGapFuel 75 SixPartition16R8QRRaw = SixPartition16R8QRVal := by
  change addLP (normGapFuel 74 SixPartition16R8QRLRaw) (normGapFuel 74 SixPartition16R8QRRRaw) = SixPartition16R8QRVal
  rw [SixPartition16R8QRLEq,SixPartition16R8QRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R8QEq : normGapFuel 76 SixPartition16R8QRaw = SixPartition16R8QVal := by
  change addLP (normGapFuel 75 SixPartition16R8QLRaw) (normGapFuel 75 SixPartition16R8QRRaw) = SixPartition16R8QVal
  rw [SixPartition16R8QLEq,SixPartition16R8QREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap16CompRow8 : normGapLP SixGap16Row8=normGapLP (compLP SixGap16CertRow8.1 SixGap16CertRow8.2) := by
  change normGapFuel 125 SixPartition16R8PRaw=normGapFuel 76 SixPartition16R8QRaw
  rw [SixPartition16R8PEq,SixPartition16R8QEq]
  rfl

def typedRow61 : LPoly := [(1,(-1,-1,-1,-1,0,0)),(25,(-1,-1,-1,0,0,0)),(16,(-1,-1,0,-1,0,0)),(4,(-1,-1,0,-1,0,1)),(1,(-1,-1,0,0,0,-1)),(99,(-1,-1,0,0,0,0)),(4,(-1,-1,0,1,0,-1)),(5,(-1,0,-1,-1,0,0)),(1,(-1,0,-1,-1,0,1)),(6,(-1,0,-1,-1,1,1)),(42,(-1,0,-1,0,0,0)),(56,(-1,0,-1,0,1,0)),(-1,(-1,0,-1,0,1,1)),(1,(-1,0,-1,1,0,-1)),(5,(-1,0,-1,1,1,0)),(150,(-1,0,0,-1,0,0)),(49,(-1,0,0,-1,0,1)),(166,(-1,0,0,-1,1,1)),(25,(-1,0,0,0,0,-1)),(659,(-1,0,0,0,0,0))]
def typedRow62 : LPoly := [(629,(-1,0,0,0,1,0)),(-46,(-1,0,0,0,1,1)),(49,(-1,0,0,1,0,-1)),(113,(-1,0,0,1,1,0)),(5,(-1,0,1,-1,0,0)),(1,(-1,0,1,-1,0,1)),(6,(-1,0,1,-1,1,1)),(42,(-1,0,1,0,0,0)),(56,(-1,0,1,0,1,0)),(-1,(-1,0,1,0,1,1)),(1,(-1,0,1,1,0,-1)),(5,(-1,0,1,1,1,0)),(16,(-1,1,0,-1,1,1)),(86,(-1,1,0,0,1,0)),(-4,(-1,1,0,0,1,1)),(12,(-1,1,0,1,1,0)),(1,(-1,1,1,-1,1,1)),(21,(-1,1,1,0,1,0)),(1,(-1,1,1,1,1,0)),(1,(0,-1,-1,-1,-1,0))]
def typedRow63 : LPoly := [(5,(0,-1,-1,-1,0,0)),(5,(0,-1,-1,-1,0,1)),(-5,(0,-1,-1,0,-1,0)),(183,(0,-1,-1,0,0,0)),(5,(0,-1,-1,1,0,-1)),(5,(0,-1,-1,1,0,0)),(12,(0,-1,0,-1,-1,0)),(29,(0,-1,0,-1,0,0)),(21,(0,-1,0,-1,0,1)),(-5,(0,-1,0,0,-1,-1)),(-24,(0,-1,0,0,-1,0)),(4,(0,-1,0,0,0,-1)),(443,(0,-1,0,0,0,0)),(4,(0,-1,0,0,0,1)),(-4,(0,-1,0,1,-1,-1)),(21,(0,-1,0,1,0,-1)),(29,(0,-1,0,1,0,0)),(-1,(0,0,-1,-1,-1,0)),(51,(0,0,-1,-1,0,0)),(62,(0,0,-1,-1,0,1))]
def typedRow64 : LPoly := [(5,(0,0,-1,0,-1,0)),(6,(0,0,-1,0,0,-1)),(1194,(0,0,-1,0,0,0)),(6,(0,0,-1,0,0,1)),(5,(0,0,-1,0,1,0)),(62,(0,0,-1,1,0,-1)),(51,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,1,0)),(-31,(0,0,0,-1,-1,0)),(701,(0,0,0,-1,0,0)),(859,(0,0,0,-1,0,1)),(20,(0,0,0,-1,1,1)),(20,(0,0,0,0,-1,-1)),(110,(0,0,0,0,-1,0)),(182,(0,0,0,0,0,-1)),(10388,(0,0,0,0,0,0)),(182,(0,0,0,0,0,1)),(110,(0,0,0,0,1,0)),(20,(0,0,0,0,1,1)),(20,(0,0,0,1,-1,-1))]
def typedRow65 : LPoly := [(859,(0,0,0,1,0,-1)),(701,(0,0,0,1,0,0)),(-31,(0,0,0,1,1,0)),(-1,(0,0,1,-1,-1,0)),(51,(0,0,1,-1,0,0)),(62,(0,0,1,-1,0,1)),(5,(0,0,1,0,-1,0)),(6,(0,0,1,0,0,-1)),(1194,(0,0,1,0,0,0)),(6,(0,0,1,0,0,1)),(5,(0,0,1,0,1,0)),(62,(0,0,1,1,0,-1)),(51,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(29,(0,1,0,-1,0,0)),(21,(0,1,0,-1,0,1)),(-4,(0,1,0,-1,1,1)),(4,(0,1,0,0,0,-1)),(443,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1))]
def typedRow66 : LPoly := [(-24,(0,1,0,0,1,0)),(-5,(0,1,0,0,1,1)),(21,(0,1,0,1,0,-1)),(29,(0,1,0,1,0,0)),(12,(0,1,0,1,1,0)),(5,(0,1,1,-1,0,0)),(5,(0,1,1,-1,0,1)),(183,(0,1,1,0,0,0)),(-5,(0,1,1,0,1,0)),(5,(0,1,1,1,0,-1)),(5,(0,1,1,1,0,0)),(1,(0,1,1,1,1,0)),(1,(1,-1,-1,-1,-1,0)),(21,(1,-1,-1,0,-1,0)),(1,(1,-1,-1,1,-1,-1)),(12,(1,-1,0,-1,-1,0)),(-4,(1,-1,0,0,-1,-1)),(86,(1,-1,0,0,-1,0)),(16,(1,-1,0,1,-1,-1)),(5,(1,0,-1,-1,-1,0))]
def typedRow67 : LPoly := [(1,(1,0,-1,-1,0,1)),(-1,(1,0,-1,0,-1,-1)),(56,(1,0,-1,0,-1,0)),(42,(1,0,-1,0,0,0)),(6,(1,0,-1,1,-1,-1)),(1,(1,0,-1,1,0,-1)),(5,(1,0,-1,1,0,0)),(113,(1,0,0,-1,-1,0)),(49,(1,0,0,-1,0,1)),(-46,(1,0,0,0,-1,-1)),(629,(1,0,0,0,-1,0)),(659,(1,0,0,0,0,0)),(25,(1,0,0,0,0,1)),(166,(1,0,0,1,-1,-1)),(49,(1,0,0,1,0,-1)),(150,(1,0,0,1,0,0)),(5,(1,0,1,-1,-1,0)),(1,(1,0,1,-1,0,1)),(-1,(1,0,1,0,-1,-1)),(56,(1,0,1,0,-1,0))]
def typedRow68 : LPoly := [(42,(1,0,1,0,0,0)),(6,(1,0,1,1,-1,-1)),(1,(1,0,1,1,0,-1)),(5,(1,0,1,1,0,0)),(4,(1,1,0,-1,0,1)),(99,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(4,(1,1,0,1,0,-1)),(16,(1,1,0,1,0,0)),(25,(1,1,1,0,0,0)),(1,(1,1,1,1,0,0))]
def SixGap16Row9 : LPoly := (((typedRow61++typedRow62)++(typedRow63++typedRow64))++((typedRow65++typedRow66)++(typedRow67++typedRow68)))
def typedRow69 : Residual := [(1718,(0,0,0,1,0,-1)),(854,(1,0,0,0,-1,0)),(280,(1,0,0,1,-1,-1)),(1402,(0,0,0,-1,0,0)),(180,(0,0,0,0,0,-1)),(214,(1,0,0,-1,-1,0)),(10,(-1,0,-1,1,1,0)),(12,(0,0,-1,0,0,1)),(102,(0,0,-1,1,0,0)),(12,(-1,0,-1,-1,1,1)),(108,(-1,0,-1,0,1,0)),(120,(0,0,-1,-1,0,1)),(2388,(0,0,-1,0,0,0)),(120,(0,0,-1,1,0,-1)),(112,(1,0,-1,0,-1,0)),(12,(1,0,-1,1,-1,-1)),(102,(0,0,-1,-1,0,0)),(12,(0,0,-1,0,0,-1)),(10,(1,0,-1,-1,-1,0)),(8,(0,-1,0,0,0,1))]
def typedRow70 : Residual := [(58,(0,-1,0,1,0,0)),(42,(0,-1,0,-1,0,1)),(886,(0,-1,0,0,0,0)),(42,(0,-1,0,1,0,-1)),(172,(1,-1,0,0,-1,0)),(32,(1,-1,0,1,-1,-1)),(42,(0,-1,0,-1,0,0)),(8,(0,-1,0,0,0,-1)),(24,(1,-1,0,-1,-1,0)),(10,(0,-1,-1,1,0,0)),(10,(0,-1,-1,-1,0,1)),(346,(0,-1,-1,0,0,0)),(10,(0,-1,-1,1,0,-1)),(42,(1,-1,-1,0,-1,0)),(2,(1,-1,-1,1,-1,-1)),(10,(0,-1,-1,-1,0,0)),(2,(1,-1,-1,-1,-1,0)),(2,(-1,0,1,-1,0,1)),(84,(-1,0,1,0,0,0)),(2,(-1,0,1,1,0,-1))]
def typedRow71 : Residual := [(10,(0,0,1,0,-1,0)),(10,(-1,0,1,-1,0,0)),(98,(-1,0,0,-1,0,1)),(1318,(-1,0,0,0,0,0)),(98,(-1,0,0,1,0,-1)),(200,(0,0,0,0,-1,0)),(40,(0,0,0,1,-1,-1)),(172,(-1,0,0,-1,0,0)),(50,(-1,0,0,0,0,-1)),(40,(0,0,0,0,-1,-1)),(2,(-1,0,-1,-1,0,1)),(80,(-1,0,-1,0,0,0)),(2,(-1,0,-1,1,0,-1)),(10,(0,0,-1,0,-1,0)),(10,(-1,0,-1,-1,0,0)),(8,(-1,-1,0,-1,0,1)),(86,(-1,-1,0,0,0,0)),(8,(-1,-1,0,1,0,-1)),(12,(-1,-1,0,-1,0,0)),(2,(-1,-1,0,0,0,-1))]
def typedRow72 : Residual := [(24,(0,-1,0,-1,-1,0)),(50,(-1,-1,-1,0,0,0)),(2,(-1,-1,-1,-1,0,0)),(2,(0,-1,-1,-1,-1,0))]
def SixGap16CertRow9 : CertRow := ([(92,(1,0,0,0,-1,0),(0,0,0,0,0,-1)),(2,(-1,0,0,1,1,0),(0,0,-1,-1,0,1)),(2,(1,0,0,-1,-1,0),(0,0,-1,1,0,-1)),(8,(1,0,0,1,-1,-1),(0,-1,0,-1,0,0)),(2,(1,0,1,0,-1,0),(-1,0,0,-1,0,0)),(62,(1,0,0,0,-1,0),(-1,0,0,-1,0,0)),(2,(1,0,0,-1,-1,0),(-1,0,-1,0,0,0)),(48,(1,0,0,0,-1,0),(-1,-1,0,0,0,0)),(8,(1,0,0,1,-1,-1),(-1,-1,0,0,0,0)),(10,(1,0,0,1,-1,-1),(-1,-1,0,-1,0,0)),(10,(0,-1,-1,0,0,0),(0,0,0,0,-1,0))],((typedRow69++typedRow70)++(typedRow71++typedRow72)))
def SixPartition16R9PLLLRaw : LPoly := [(1,(-1,-1,-1,-1,0,0)),(25,(-1,-1,-1,0,0,0)),(16,(-1,-1,0,-1,0,0)),(4,(-1,-1,0,-1,0,1)),(1,(-1,-1,0,0,0,-1)),(99,(-1,-1,0,0,0,0)),(4,(-1,-1,0,1,0,-1)),(5,(-1,0,-1,-1,0,0)),(1,(-1,0,-1,-1,0,1)),(6,(-1,0,-1,-1,1,1)),(42,(-1,0,-1,0,0,0)),(56,(-1,0,-1,0,1,0)),(-1,(-1,0,-1,0,1,1)),(1,(-1,0,-1,1,0,-1)),(5,(-1,0,-1,1,1,0)),(150,(-1,0,0,-1,0,0)),(49,(-1,0,0,-1,0,1)),(166,(-1,0,0,-1,1,1))]
def SixPartition16R9PLLLVal : LPoly := [(166,(1,0,0,1,-1,-1)),(49,(1,0,0,1,0,-1)),(150,(1,0,0,1,0,0)),(5,(1,0,1,-1,-1,0)),(1,(1,0,1,-1,0,1)),(-1,(1,0,1,0,-1,-1)),(56,(1,0,1,0,-1,0)),(42,(1,0,1,0,0,0)),(6,(1,0,1,1,-1,-1)),(1,(1,0,1,1,0,-1)),(5,(1,0,1,1,0,0)),(4,(1,1,0,-1,0,1)),(99,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(4,(1,1,0,1,0,-1)),(16,(1,1,0,1,0,0)),(25,(1,1,1,0,0,0)),(1,(1,1,1,1,0,0))]

def SixPartition16R9PLLRRaw : LPoly := [(25,(-1,0,0,0,0,-1)),(659,(-1,0,0,0,0,0)),(629,(-1,0,0,0,1,0)),(-46,(-1,0,0,0,1,1)),(49,(-1,0,0,1,0,-1)),(113,(-1,0,0,1,1,0)),(5,(-1,0,1,-1,0,0)),(1,(-1,0,1,-1,0,1)),(6,(-1,0,1,-1,1,1)),(42,(-1,0,1,0,0,0)),(56,(-1,0,1,0,1,0)),(-1,(-1,0,1,0,1,1)),(1,(-1,0,1,1,0,-1)),(5,(-1,0,1,1,1,0)),(16,(-1,1,0,-1,1,1)),(86,(-1,1,0,0,1,0)),(-4,(-1,1,0,0,1,1)),(12,(-1,1,0,1,1,0)),(1,(-1,1,1,-1,1,1))]
def SixPartition16R9PLLRVal : LPoly := [(1,(1,-1,-1,1,-1,-1)),(12,(1,-1,0,-1,-1,0)),(-4,(1,-1,0,0,-1,-1)),(86,(1,-1,0,0,-1,0)),(16,(1,-1,0,1,-1,-1)),(5,(1,0,-1,-1,-1,0)),(1,(1,0,-1,-1,0,1)),(-1,(1,0,-1,0,-1,-1)),(56,(1,0,-1,0,-1,0)),(42,(1,0,-1,0,0,0)),(6,(1,0,-1,1,-1,-1)),(1,(1,0,-1,1,0,-1)),(5,(1,0,-1,1,0,0)),(113,(1,0,0,-1,-1,0)),(49,(1,0,0,-1,0,1)),(-46,(1,0,0,0,-1,-1)),(629,(1,0,0,0,-1,0)),(659,(1,0,0,0,0,0)),(25,(1,0,0,0,0,1))]

def SixPartition16R9PLLRaw : LPoly := SixPartition16R9PLLLRaw++SixPartition16R9PLLRRaw
def typedRow73 : LPoly := [(1,(1,-1,-1,1,-1,-1)),(12,(1,-1,0,-1,-1,0)),(-4,(1,-1,0,0,-1,-1)),(86,(1,-1,0,0,-1,0)),(16,(1,-1,0,1,-1,-1)),(5,(1,0,-1,-1,-1,0)),(1,(1,0,-1,-1,0,1)),(-1,(1,0,-1,0,-1,-1)),(56,(1,0,-1,0,-1,0)),(42,(1,0,-1,0,0,0)),(6,(1,0,-1,1,-1,-1)),(1,(1,0,-1,1,0,-1)),(5,(1,0,-1,1,0,0)),(113,(1,0,0,-1,-1,0)),(49,(1,0,0,-1,0,1)),(-46,(1,0,0,0,-1,-1)),(629,(1,0,0,0,-1,0)),(659,(1,0,0,0,0,0)),(25,(1,0,0,0,0,1)),(166,(1,0,0,1,-1,-1))]
def typedRow74 : LPoly := [(49,(1,0,0,1,0,-1)),(150,(1,0,0,1,0,0)),(5,(1,0,1,-1,-1,0)),(1,(1,0,1,-1,0,1)),(-1,(1,0,1,0,-1,-1)),(56,(1,0,1,0,-1,0)),(42,(1,0,1,0,0,0)),(6,(1,0,1,1,-1,-1)),(1,(1,0,1,1,0,-1)),(5,(1,0,1,1,0,0)),(4,(1,1,0,-1,0,1)),(99,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(4,(1,1,0,1,0,-1)),(16,(1,1,0,1,0,0)),(25,(1,1,1,0,0,0)),(1,(1,1,1,1,0,0))]
def SixPartition16R9PLLVal : LPoly := (typedRow73++typedRow74)

def SixPartition16R9PLRLRaw : LPoly := [(21,(-1,1,1,0,1,0)),(1,(-1,1,1,1,1,0)),(1,(0,-1,-1,-1,-1,0)),(5,(0,-1,-1,-1,0,0)),(5,(0,-1,-1,-1,0,1)),(-5,(0,-1,-1,0,-1,0)),(183,(0,-1,-1,0,0,0)),(5,(0,-1,-1,1,0,-1)),(5,(0,-1,-1,1,0,0)),(12,(0,-1,0,-1,-1,0)),(29,(0,-1,0,-1,0,0)),(21,(0,-1,0,-1,0,1)),(-5,(0,-1,0,0,-1,-1)),(-24,(0,-1,0,0,-1,0)),(4,(0,-1,0,0,0,-1)),(443,(0,-1,0,0,0,0)),(4,(0,-1,0,0,0,1)),(-4,(0,-1,0,1,-1,-1)),(21,(0,-1,0,1,0,-1))]
def SixPartition16R9PLRLVal : LPoly := [(21,(0,1,0,-1,0,1)),(-4,(0,1,0,-1,1,1)),(4,(0,1,0,0,0,-1)),(443,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-24,(0,1,0,0,1,0)),(-5,(0,1,0,0,1,1)),(21,(0,1,0,1,0,-1)),(29,(0,1,0,1,0,0)),(12,(0,1,0,1,1,0)),(5,(0,1,1,-1,0,0)),(5,(0,1,1,-1,0,1)),(183,(0,1,1,0,0,0)),(-5,(0,1,1,0,1,0)),(5,(0,1,1,1,0,-1)),(5,(0,1,1,1,0,0)),(1,(0,1,1,1,1,0)),(1,(1,-1,-1,-1,-1,0)),(21,(1,-1,-1,0,-1,0))]

def SixPartition16R9PLRRRaw : LPoly := [(29,(0,-1,0,1,0,0)),(-1,(0,0,-1,-1,-1,0)),(51,(0,0,-1,-1,0,0)),(62,(0,0,-1,-1,0,1)),(5,(0,0,-1,0,-1,0)),(6,(0,0,-1,0,0,-1)),(1194,(0,0,-1,0,0,0)),(6,(0,0,-1,0,0,1)),(5,(0,0,-1,0,1,0)),(62,(0,0,-1,1,0,-1)),(51,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,1,0)),(-31,(0,0,0,-1,-1,0)),(701,(0,0,0,-1,0,0)),(859,(0,0,0,-1,0,1)),(20,(0,0,0,-1,1,1)),(20,(0,0,0,0,-1,-1)),(110,(0,0,0,0,-1,0)),(182,(0,0,0,0,0,-1))]
def SixPartition16R9PLRRVal : LPoly := [(182,(0,0,0,0,0,1)),(110,(0,0,0,0,1,0)),(20,(0,0,0,0,1,1)),(20,(0,0,0,1,-1,-1)),(859,(0,0,0,1,0,-1)),(701,(0,0,0,1,0,0)),(-31,(0,0,0,1,1,0)),(-1,(0,0,1,-1,-1,0)),(51,(0,0,1,-1,0,0)),(62,(0,0,1,-1,0,1)),(5,(0,0,1,0,-1,0)),(6,(0,0,1,0,0,-1)),(1194,(0,0,1,0,0,0)),(6,(0,0,1,0,0,1)),(5,(0,0,1,0,1,0)),(62,(0,0,1,1,0,-1)),(51,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(29,(0,1,0,-1,0,0))]

def SixPartition16R9PLRRaw : LPoly := SixPartition16R9PLRLRaw++SixPartition16R9PLRRRaw
def typedRow75 : LPoly := [(182,(0,0,0,0,0,1)),(110,(0,0,0,0,1,0)),(20,(0,0,0,0,1,1)),(20,(0,0,0,1,-1,-1)),(859,(0,0,0,1,0,-1)),(701,(0,0,0,1,0,0)),(-31,(0,0,0,1,1,0)),(-1,(0,0,1,-1,-1,0)),(51,(0,0,1,-1,0,0)),(62,(0,0,1,-1,0,1)),(5,(0,0,1,0,-1,0)),(6,(0,0,1,0,0,-1)),(1194,(0,0,1,0,0,0)),(6,(0,0,1,0,0,1)),(5,(0,0,1,0,1,0)),(62,(0,0,1,1,0,-1)),(51,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(29,(0,1,0,-1,0,0)),(21,(0,1,0,-1,0,1))]
def typedRow76 : LPoly := [(-4,(0,1,0,-1,1,1)),(4,(0,1,0,0,0,-1)),(443,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-24,(0,1,0,0,1,0)),(-5,(0,1,0,0,1,1)),(21,(0,1,0,1,0,-1)),(29,(0,1,0,1,0,0)),(12,(0,1,0,1,1,0)),(5,(0,1,1,-1,0,0)),(5,(0,1,1,-1,0,1)),(183,(0,1,1,0,0,0)),(-5,(0,1,1,0,1,0)),(5,(0,1,1,1,0,-1)),(5,(0,1,1,1,0,0)),(1,(0,1,1,1,1,0)),(1,(1,-1,-1,-1,-1,0)),(21,(1,-1,-1,0,-1,0))]
def SixPartition16R9PLRVal : LPoly := (typedRow75++typedRow76)

def SixPartition16R9PLRaw : LPoly := SixPartition16R9PLLRaw++SixPartition16R9PLRRaw
def typedRow77 : LPoly := [(182,(0,0,0,0,0,1)),(110,(0,0,0,0,1,0)),(20,(0,0,0,0,1,1)),(20,(0,0,0,1,-1,-1)),(859,(0,0,0,1,0,-1)),(701,(0,0,0,1,0,0)),(-31,(0,0,0,1,1,0)),(-1,(0,0,1,-1,-1,0)),(51,(0,0,1,-1,0,0)),(62,(0,0,1,-1,0,1)),(5,(0,0,1,0,-1,0)),(6,(0,0,1,0,0,-1)),(1194,(0,0,1,0,0,0)),(6,(0,0,1,0,0,1)),(5,(0,0,1,0,1,0)),(62,(0,0,1,1,0,-1)),(51,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(29,(0,1,0,-1,0,0)),(21,(0,1,0,-1,0,1))]
def typedRow78 : LPoly := [(-4,(0,1,0,-1,1,1)),(4,(0,1,0,0,0,-1)),(443,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-24,(0,1,0,0,1,0)),(-5,(0,1,0,0,1,1)),(21,(0,1,0,1,0,-1)),(29,(0,1,0,1,0,0)),(12,(0,1,0,1,1,0)),(5,(0,1,1,-1,0,0)),(5,(0,1,1,-1,0,1)),(183,(0,1,1,0,0,0)),(-5,(0,1,1,0,1,0)),(5,(0,1,1,1,0,-1)),(5,(0,1,1,1,0,0)),(1,(0,1,1,1,1,0)),(1,(1,-1,-1,-1,-1,0)),(21,(1,-1,-1,0,-1,0)),(1,(1,-1,-1,1,-1,-1)),(12,(1,-1,0,-1,-1,0))]
def typedRow79 : LPoly := [(-4,(1,-1,0,0,-1,-1)),(86,(1,-1,0,0,-1,0)),(16,(1,-1,0,1,-1,-1)),(5,(1,0,-1,-1,-1,0)),(1,(1,0,-1,-1,0,1)),(-1,(1,0,-1,0,-1,-1)),(56,(1,0,-1,0,-1,0)),(42,(1,0,-1,0,0,0)),(6,(1,0,-1,1,-1,-1)),(1,(1,0,-1,1,0,-1)),(5,(1,0,-1,1,0,0)),(113,(1,0,0,-1,-1,0)),(49,(1,0,0,-1,0,1)),(-46,(1,0,0,0,-1,-1)),(629,(1,0,0,0,-1,0)),(659,(1,0,0,0,0,0)),(25,(1,0,0,0,0,1)),(166,(1,0,0,1,-1,-1)),(49,(1,0,0,1,0,-1)),(150,(1,0,0,1,0,0))]
def typedRow80 : LPoly := [(5,(1,0,1,-1,-1,0)),(1,(1,0,1,-1,0,1)),(-1,(1,0,1,0,-1,-1)),(56,(1,0,1,0,-1,0)),(42,(1,0,1,0,0,0)),(6,(1,0,1,1,-1,-1)),(1,(1,0,1,1,0,-1)),(5,(1,0,1,1,0,0)),(4,(1,1,0,-1,0,1)),(99,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(4,(1,1,0,1,0,-1)),(16,(1,1,0,1,0,0)),(25,(1,1,1,0,0,0)),(1,(1,1,1,1,0,0))]
def SixPartition16R9PLVal : LPoly := ((typedRow77++typedRow78)++(typedRow79++typedRow80))

def SixPartition16R9PRLLRaw : LPoly := [(10388,(0,0,0,0,0,0)),(182,(0,0,0,0,0,1)),(110,(0,0,0,0,1,0)),(20,(0,0,0,0,1,1)),(20,(0,0,0,1,-1,-1)),(859,(0,0,0,1,0,-1)),(701,(0,0,0,1,0,0)),(-31,(0,0,0,1,1,0)),(-1,(0,0,1,-1,-1,0)),(51,(0,0,1,-1,0,0)),(62,(0,0,1,-1,0,1)),(5,(0,0,1,0,-1,0)),(6,(0,0,1,0,0,-1)),(1194,(0,0,1,0,0,0)),(6,(0,0,1,0,0,1)),(5,(0,0,1,0,1,0)),(62,(0,0,1,1,0,-1)),(51,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0))]
def SixPartition16R9PRLLVal : LPoly := [(182,(0,0,0,0,0,1)),(110,(0,0,0,0,1,0)),(20,(0,0,0,0,1,1)),(20,(0,0,0,1,-1,-1)),(859,(0,0,0,1,0,-1)),(701,(0,0,0,1,0,0)),(-31,(0,0,0,1,1,0)),(-1,(0,0,1,-1,-1,0)),(51,(0,0,1,-1,0,0)),(62,(0,0,1,-1,0,1)),(5,(0,0,1,0,-1,0)),(6,(0,0,1,0,0,-1)),(1194,(0,0,1,0,0,0)),(6,(0,0,1,0,0,1)),(5,(0,0,1,0,1,0)),(62,(0,0,1,1,0,-1)),(51,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0))]

def SixPartition16R9PRLRRaw : LPoly := [(29,(0,1,0,-1,0,0)),(21,(0,1,0,-1,0,1)),(-4,(0,1,0,-1,1,1)),(4,(0,1,0,0,0,-1)),(443,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-24,(0,1,0,0,1,0)),(-5,(0,1,0,0,1,1)),(21,(0,1,0,1,0,-1)),(29,(0,1,0,1,0,0)),(12,(0,1,0,1,1,0)),(5,(0,1,1,-1,0,0)),(5,(0,1,1,-1,0,1)),(183,(0,1,1,0,0,0)),(-5,(0,1,1,0,1,0)),(5,(0,1,1,1,0,-1)),(5,(0,1,1,1,0,0)),(1,(0,1,1,1,1,0)),(1,(1,-1,-1,-1,-1,0))]
def SixPartition16R9PRLRVal : LPoly := [(29,(0,1,0,-1,0,0)),(21,(0,1,0,-1,0,1)),(-4,(0,1,0,-1,1,1)),(4,(0,1,0,0,0,-1)),(443,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-24,(0,1,0,0,1,0)),(-5,(0,1,0,0,1,1)),(21,(0,1,0,1,0,-1)),(29,(0,1,0,1,0,0)),(12,(0,1,0,1,1,0)),(5,(0,1,1,-1,0,0)),(5,(0,1,1,-1,0,1)),(183,(0,1,1,0,0,0)),(-5,(0,1,1,0,1,0)),(5,(0,1,1,1,0,-1)),(5,(0,1,1,1,0,0)),(1,(0,1,1,1,1,0)),(1,(1,-1,-1,-1,-1,0))]

def SixPartition16R9PRLRaw : LPoly := SixPartition16R9PRLLRaw++SixPartition16R9PRLRRaw
def typedRow81 : LPoly := [(182,(0,0,0,0,0,1)),(110,(0,0,0,0,1,0)),(20,(0,0,0,0,1,1)),(20,(0,0,0,1,-1,-1)),(859,(0,0,0,1,0,-1)),(701,(0,0,0,1,0,0)),(-31,(0,0,0,1,1,0)),(-1,(0,0,1,-1,-1,0)),(51,(0,0,1,-1,0,0)),(62,(0,0,1,-1,0,1)),(5,(0,0,1,0,-1,0)),(6,(0,0,1,0,0,-1)),(1194,(0,0,1,0,0,0)),(6,(0,0,1,0,0,1)),(5,(0,0,1,0,1,0)),(62,(0,0,1,1,0,-1)),(51,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(29,(0,1,0,-1,0,0)),(21,(0,1,0,-1,0,1))]
def typedRow82 : LPoly := [(-4,(0,1,0,-1,1,1)),(4,(0,1,0,0,0,-1)),(443,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-24,(0,1,0,0,1,0)),(-5,(0,1,0,0,1,1)),(21,(0,1,0,1,0,-1)),(29,(0,1,0,1,0,0)),(12,(0,1,0,1,1,0)),(5,(0,1,1,-1,0,0)),(5,(0,1,1,-1,0,1)),(183,(0,1,1,0,0,0)),(-5,(0,1,1,0,1,0)),(5,(0,1,1,1,0,-1)),(5,(0,1,1,1,0,0)),(1,(0,1,1,1,1,0)),(1,(1,-1,-1,-1,-1,0))]
def SixPartition16R9PRLVal : LPoly := (typedRow81++typedRow82)

def SixPartition16R9PRRLRaw : LPoly := [(21,(1,-1,-1,0,-1,0)),(1,(1,-1,-1,1,-1,-1)),(12,(1,-1,0,-1,-1,0)),(-4,(1,-1,0,0,-1,-1)),(86,(1,-1,0,0,-1,0)),(16,(1,-1,0,1,-1,-1)),(5,(1,0,-1,-1,-1,0)),(1,(1,0,-1,-1,0,1)),(-1,(1,0,-1,0,-1,-1)),(56,(1,0,-1,0,-1,0)),(42,(1,0,-1,0,0,0)),(6,(1,0,-1,1,-1,-1)),(1,(1,0,-1,1,0,-1)),(5,(1,0,-1,1,0,0)),(113,(1,0,0,-1,-1,0)),(49,(1,0,0,-1,0,1)),(-46,(1,0,0,0,-1,-1)),(629,(1,0,0,0,-1,0)),(659,(1,0,0,0,0,0))]
def SixPartition16R9PRRLVal : LPoly := [(21,(1,-1,-1,0,-1,0)),(1,(1,-1,-1,1,-1,-1)),(12,(1,-1,0,-1,-1,0)),(-4,(1,-1,0,0,-1,-1)),(86,(1,-1,0,0,-1,0)),(16,(1,-1,0,1,-1,-1)),(5,(1,0,-1,-1,-1,0)),(1,(1,0,-1,-1,0,1)),(-1,(1,0,-1,0,-1,-1)),(56,(1,0,-1,0,-1,0)),(42,(1,0,-1,0,0,0)),(6,(1,0,-1,1,-1,-1)),(1,(1,0,-1,1,0,-1)),(5,(1,0,-1,1,0,0)),(113,(1,0,0,-1,-1,0)),(49,(1,0,0,-1,0,1)),(-46,(1,0,0,0,-1,-1)),(629,(1,0,0,0,-1,0)),(659,(1,0,0,0,0,0))]

def SixPartition16R9PRRRRaw : LPoly := [(25,(1,0,0,0,0,1)),(166,(1,0,0,1,-1,-1)),(49,(1,0,0,1,0,-1)),(150,(1,0,0,1,0,0)),(5,(1,0,1,-1,-1,0)),(1,(1,0,1,-1,0,1)),(-1,(1,0,1,0,-1,-1)),(56,(1,0,1,0,-1,0)),(42,(1,0,1,0,0,0)),(6,(1,0,1,1,-1,-1)),(1,(1,0,1,1,0,-1)),(5,(1,0,1,1,0,0)),(4,(1,1,0,-1,0,1)),(99,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(4,(1,1,0,1,0,-1)),(16,(1,1,0,1,0,0)),(25,(1,1,1,0,0,0)),(1,(1,1,1,1,0,0))]
def SixPartition16R9PRRRVal : LPoly := [(25,(1,0,0,0,0,1)),(166,(1,0,0,1,-1,-1)),(49,(1,0,0,1,0,-1)),(150,(1,0,0,1,0,0)),(5,(1,0,1,-1,-1,0)),(1,(1,0,1,-1,0,1)),(-1,(1,0,1,0,-1,-1)),(56,(1,0,1,0,-1,0)),(42,(1,0,1,0,0,0)),(6,(1,0,1,1,-1,-1)),(1,(1,0,1,1,0,-1)),(5,(1,0,1,1,0,0)),(4,(1,1,0,-1,0,1)),(99,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(4,(1,1,0,1,0,-1)),(16,(1,1,0,1,0,0)),(25,(1,1,1,0,0,0)),(1,(1,1,1,1,0,0))]

def SixPartition16R9PRRRaw : LPoly := SixPartition16R9PRRLRaw++SixPartition16R9PRRRRaw
def typedRow83 : LPoly := [(21,(1,-1,-1,0,-1,0)),(1,(1,-1,-1,1,-1,-1)),(12,(1,-1,0,-1,-1,0)),(-4,(1,-1,0,0,-1,-1)),(86,(1,-1,0,0,-1,0)),(16,(1,-1,0,1,-1,-1)),(5,(1,0,-1,-1,-1,0)),(1,(1,0,-1,-1,0,1)),(-1,(1,0,-1,0,-1,-1)),(56,(1,0,-1,0,-1,0)),(42,(1,0,-1,0,0,0)),(6,(1,0,-1,1,-1,-1)),(1,(1,0,-1,1,0,-1)),(5,(1,0,-1,1,0,0)),(113,(1,0,0,-1,-1,0)),(49,(1,0,0,-1,0,1)),(-46,(1,0,0,0,-1,-1)),(629,(1,0,0,0,-1,0)),(659,(1,0,0,0,0,0)),(25,(1,0,0,0,0,1))]
def typedRow84 : LPoly := [(166,(1,0,0,1,-1,-1)),(49,(1,0,0,1,0,-1)),(150,(1,0,0,1,0,0)),(5,(1,0,1,-1,-1,0)),(1,(1,0,1,-1,0,1)),(-1,(1,0,1,0,-1,-1)),(56,(1,0,1,0,-1,0)),(42,(1,0,1,0,0,0)),(6,(1,0,1,1,-1,-1)),(1,(1,0,1,1,0,-1)),(5,(1,0,1,1,0,0)),(4,(1,1,0,-1,0,1)),(99,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(4,(1,1,0,1,0,-1)),(16,(1,1,0,1,0,0)),(25,(1,1,1,0,0,0)),(1,(1,1,1,1,0,0))]
def SixPartition16R9PRRVal : LPoly := (typedRow83++typedRow84)

def SixPartition16R9PRRaw : LPoly := SixPartition16R9PRLRaw++SixPartition16R9PRRRaw
def typedRow85 : LPoly := [(182,(0,0,0,0,0,1)),(110,(0,0,0,0,1,0)),(20,(0,0,0,0,1,1)),(20,(0,0,0,1,-1,-1)),(859,(0,0,0,1,0,-1)),(701,(0,0,0,1,0,0)),(-31,(0,0,0,1,1,0)),(-1,(0,0,1,-1,-1,0)),(51,(0,0,1,-1,0,0)),(62,(0,0,1,-1,0,1)),(5,(0,0,1,0,-1,0)),(6,(0,0,1,0,0,-1)),(1194,(0,0,1,0,0,0)),(6,(0,0,1,0,0,1)),(5,(0,0,1,0,1,0)),(62,(0,0,1,1,0,-1)),(51,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(29,(0,1,0,-1,0,0)),(21,(0,1,0,-1,0,1))]
def typedRow86 : LPoly := [(-4,(0,1,0,-1,1,1)),(4,(0,1,0,0,0,-1)),(443,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-24,(0,1,0,0,1,0)),(-5,(0,1,0,0,1,1)),(21,(0,1,0,1,0,-1)),(29,(0,1,0,1,0,0)),(12,(0,1,0,1,1,0)),(5,(0,1,1,-1,0,0)),(5,(0,1,1,-1,0,1)),(183,(0,1,1,0,0,0)),(-5,(0,1,1,0,1,0)),(5,(0,1,1,1,0,-1)),(5,(0,1,1,1,0,0)),(1,(0,1,1,1,1,0)),(1,(1,-1,-1,-1,-1,0)),(21,(1,-1,-1,0,-1,0)),(1,(1,-1,-1,1,-1,-1)),(12,(1,-1,0,-1,-1,0))]
def typedRow87 : LPoly := [(-4,(1,-1,0,0,-1,-1)),(86,(1,-1,0,0,-1,0)),(16,(1,-1,0,1,-1,-1)),(5,(1,0,-1,-1,-1,0)),(1,(1,0,-1,-1,0,1)),(-1,(1,0,-1,0,-1,-1)),(56,(1,0,-1,0,-1,0)),(42,(1,0,-1,0,0,0)),(6,(1,0,-1,1,-1,-1)),(1,(1,0,-1,1,0,-1)),(5,(1,0,-1,1,0,0)),(113,(1,0,0,-1,-1,0)),(49,(1,0,0,-1,0,1)),(-46,(1,0,0,0,-1,-1)),(629,(1,0,0,0,-1,0)),(659,(1,0,0,0,0,0)),(25,(1,0,0,0,0,1)),(166,(1,0,0,1,-1,-1)),(49,(1,0,0,1,0,-1)),(150,(1,0,0,1,0,0))]
def typedRow88 : LPoly := [(5,(1,0,1,-1,-1,0)),(1,(1,0,1,-1,0,1)),(-1,(1,0,1,0,-1,-1)),(56,(1,0,1,0,-1,0)),(42,(1,0,1,0,0,0)),(6,(1,0,1,1,-1,-1)),(1,(1,0,1,1,0,-1)),(5,(1,0,1,1,0,0)),(4,(1,1,0,-1,0,1)),(99,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(4,(1,1,0,1,0,-1)),(16,(1,1,0,1,0,0)),(25,(1,1,1,0,0,0)),(1,(1,1,1,1,0,0))]
def SixPartition16R9PRVal : LPoly := ((typedRow85++typedRow86)++(typedRow87++typedRow88))

def SixPartition16R9PRaw : LPoly := SixPartition16R9PLRaw++SixPartition16R9PRRaw
def typedRow89 : LPoly := [(364,(0,0,0,0,0,1)),(220,(0,0,0,0,1,0)),(40,(0,0,0,0,1,1)),(40,(0,0,0,1,-1,-1)),(1718,(0,0,0,1,0,-1)),(1402,(0,0,0,1,0,0)),(-62,(0,0,0,1,1,0)),(-2,(0,0,1,-1,-1,0)),(102,(0,0,1,-1,0,0)),(124,(0,0,1,-1,0,1)),(10,(0,0,1,0,-1,0)),(12,(0,0,1,0,0,-1)),(2388,(0,0,1,0,0,0)),(12,(0,0,1,0,0,1)),(10,(0,0,1,0,1,0)),(124,(0,0,1,1,0,-1)),(102,(0,0,1,1,0,0)),(-2,(0,0,1,1,1,0)),(58,(0,1,0,-1,0,0)),(42,(0,1,0,-1,0,1))]
def typedRow90 : LPoly := [(-8,(0,1,0,-1,1,1)),(8,(0,1,0,0,0,-1)),(886,(0,1,0,0,0,0)),(8,(0,1,0,0,0,1)),(-48,(0,1,0,0,1,0)),(-10,(0,1,0,0,1,1)),(42,(0,1,0,1,0,-1)),(58,(0,1,0,1,0,0)),(24,(0,1,0,1,1,0)),(10,(0,1,1,-1,0,0)),(10,(0,1,1,-1,0,1)),(366,(0,1,1,0,0,0)),(-10,(0,1,1,0,1,0)),(10,(0,1,1,1,0,-1)),(10,(0,1,1,1,0,0)),(2,(0,1,1,1,1,0)),(2,(1,-1,-1,-1,-1,0)),(42,(1,-1,-1,0,-1,0)),(2,(1,-1,-1,1,-1,-1)),(24,(1,-1,0,-1,-1,0))]
def typedRow91 : LPoly := [(-8,(1,-1,0,0,-1,-1)),(172,(1,-1,0,0,-1,0)),(32,(1,-1,0,1,-1,-1)),(10,(1,0,-1,-1,-1,0)),(2,(1,0,-1,-1,0,1)),(-2,(1,0,-1,0,-1,-1)),(112,(1,0,-1,0,-1,0)),(84,(1,0,-1,0,0,0)),(12,(1,0,-1,1,-1,-1)),(2,(1,0,-1,1,0,-1)),(10,(1,0,-1,1,0,0)),(226,(1,0,0,-1,-1,0)),(98,(1,0,0,-1,0,1)),(-92,(1,0,0,0,-1,-1)),(1258,(1,0,0,0,-1,0)),(1318,(1,0,0,0,0,0)),(50,(1,0,0,0,0,1)),(332,(1,0,0,1,-1,-1)),(98,(1,0,0,1,0,-1)),(300,(1,0,0,1,0,0))]
def typedRow92 : LPoly := [(10,(1,0,1,-1,-1,0)),(2,(1,0,1,-1,0,1)),(-2,(1,0,1,0,-1,-1)),(112,(1,0,1,0,-1,0)),(84,(1,0,1,0,0,0)),(12,(1,0,1,1,-1,-1)),(2,(1,0,1,1,0,-1)),(10,(1,0,1,1,0,0)),(8,(1,1,0,-1,0,1)),(198,(1,1,0,0,0,0)),(2,(1,1,0,0,0,1)),(8,(1,1,0,1,0,-1)),(32,(1,1,0,1,0,0)),(50,(1,1,1,0,0,0)),(2,(1,1,1,1,0,0))]
def SixPartition16R9PVal : LPoly := ((typedRow89++typedRow90)++(typedRow91++typedRow92))

def typedRow93 : LPoly := [(184,(1,0,0,0,-1,0)),(184,(0,0,0,0,0,-1)),(-92,(1,0,0,0,-1,-1)),(4,(-1,0,0,1,1,0)),(4,(0,0,-1,-1,0,1)),(-2,(-1,0,-1,0,1,1)),(4,(1,0,0,-1,-1,0)),(4,(0,0,-1,1,0,-1)),(-2,(1,0,-1,0,-1,-1)),(16,(1,0,0,1,-1,-1)),(16,(0,-1,0,-1,0,0)),(-8,(1,-1,0,0,-1,-1)),(4,(1,0,1,0,-1,0)),(4,(-1,0,0,-1,0,0)),(-2,(0,0,1,-1,-1,0)),(124,(1,0,0,0,-1,0)),(124,(-1,0,0,-1,0,0)),(-62,(0,0,0,-1,-1,0)),(4,(1,0,0,-1,-1,0)),(4,(-1,0,-1,0,0,0))]
def typedRow94 : LPoly := [(-2,(0,0,-1,-1,-1,0)),(96,(1,0,0,0,-1,0)),(96,(-1,-1,0,0,0,0)),(-48,(0,-1,0,0,-1,0))]
def SixPartition16R9QLLRaw : LPoly := (typedRow93++typedRow94)
def SixPartition16R9QLLVal : LPoly := [(184,(0,0,0,0,0,1)),(-62,(0,0,0,1,1,0)),(-2,(0,0,1,-1,-1,0)),(4,(0,0,1,-1,0,1)),(4,(0,0,1,1,0,-1)),(-2,(0,0,1,1,1,0)),(-48,(0,1,0,0,1,0)),(16,(0,1,0,1,0,0)),(-8,(1,-1,0,0,-1,-1)),(-2,(1,0,-1,0,-1,-1)),(12,(1,0,0,-1,-1,0)),(-92,(1,0,0,0,-1,-1)),(404,(1,0,0,0,-1,0)),(16,(1,0,0,1,-1,-1)),(128,(1,0,0,1,0,0)),(-2,(1,0,1,0,-1,-1)),(4,(1,0,1,0,-1,0)),(4,(1,0,1,0,0,0)),(96,(1,1,0,0,0,0))]

def typedRow95 : LPoly := [(16,(1,0,0,1,-1,-1)),(16,(-1,-1,0,0,0,0)),(-8,(0,-1,0,1,-1,-1)),(20,(1,0,0,1,-1,-1)),(20,(-1,-1,0,-1,0,0)),(-10,(0,-1,0,0,-1,-1)),(20,(0,-1,-1,0,0,0)),(20,(0,0,0,0,-1,0)),(-10,(0,-1,-1,0,-1,0)),(1718,(0,0,0,1,0,-1)),(854,(1,0,0,0,-1,0)),(280,(1,0,0,1,-1,-1)),(1402,(0,0,0,-1,0,0)),(180,(0,0,0,0,0,-1)),(214,(1,0,0,-1,-1,0)),(10,(-1,0,-1,1,1,0)),(12,(0,0,-1,0,0,1)),(102,(0,0,-1,1,0,0)),(12,(-1,0,-1,-1,1,1)),(108,(-1,0,-1,0,1,0))]
def typedRow96 : LPoly := [(120,(0,0,-1,-1,0,1)),(2388,(0,0,-1,0,0,0)),(120,(0,0,-1,1,0,-1)),(112,(1,0,-1,0,-1,0))]
def SixPartition16R9QLRRaw : LPoly := (typedRow95++typedRow96)
def typedRow97 : LPoly := [(180,(0,0,0,0,0,1)),(20,(0,0,0,0,1,0)),(1718,(0,0,0,1,0,-1)),(1402,(0,0,0,1,0,0)),(102,(0,0,1,-1,0,0)),(120,(0,0,1,-1,0,1)),(12,(0,0,1,0,0,-1)),(2388,(0,0,1,0,0,0)),(120,(0,0,1,1,0,-1)),(-8,(0,1,0,-1,1,1)),(-10,(0,1,0,0,1,1)),(20,(0,1,1,0,0,0)),(-10,(0,1,1,0,1,0)),(112,(1,0,-1,0,-1,0)),(214,(1,0,0,-1,-1,0)),(854,(1,0,0,0,-1,0)),(316,(1,0,0,1,-1,-1)),(10,(1,0,1,-1,-1,0)),(108,(1,0,1,0,-1,0)),(12,(1,0,1,1,-1,-1))]
def typedRow98 : LPoly := [(16,(1,1,0,0,0,0)),(20,(1,1,0,1,0,0))]
def SixPartition16R9QLRVal : LPoly := (typedRow97++typedRow98)

def SixPartition16R9QLRaw : LPoly := SixPartition16R9QLLRaw++SixPartition16R9QLRRaw
def typedRow99 : LPoly := [(364,(0,0,0,0,0,1)),(20,(0,0,0,0,1,0)),(1718,(0,0,0,1,0,-1)),(1402,(0,0,0,1,0,0)),(-62,(0,0,0,1,1,0)),(-2,(0,0,1,-1,-1,0)),(102,(0,0,1,-1,0,0)),(124,(0,0,1,-1,0,1)),(12,(0,0,1,0,0,-1)),(2388,(0,0,1,0,0,0)),(124,(0,0,1,1,0,-1)),(-2,(0,0,1,1,1,0)),(-8,(0,1,0,-1,1,1)),(-48,(0,1,0,0,1,0)),(-10,(0,1,0,0,1,1)),(16,(0,1,0,1,0,0)),(20,(0,1,1,0,0,0)),(-10,(0,1,1,0,1,0)),(-8,(1,-1,0,0,-1,-1)),(-2,(1,0,-1,0,-1,-1))]
def typedRow100 : LPoly := [(112,(1,0,-1,0,-1,0)),(226,(1,0,0,-1,-1,0)),(-92,(1,0,0,0,-1,-1)),(1258,(1,0,0,0,-1,0)),(332,(1,0,0,1,-1,-1)),(128,(1,0,0,1,0,0)),(10,(1,0,1,-1,-1,0)),(-2,(1,0,1,0,-1,-1)),(112,(1,0,1,0,-1,0)),(4,(1,0,1,0,0,0)),(12,(1,0,1,1,-1,-1)),(112,(1,1,0,0,0,0)),(20,(1,1,0,1,0,0))]
def SixPartition16R9QLVal : LPoly := (typedRow99++typedRow100)

def typedRow101 : LPoly := [(12,(1,0,-1,1,-1,-1)),(102,(0,0,-1,-1,0,0)),(12,(0,0,-1,0,0,-1)),(10,(1,0,-1,-1,-1,0)),(8,(0,-1,0,0,0,1)),(58,(0,-1,0,1,0,0)),(42,(0,-1,0,-1,0,1)),(886,(0,-1,0,0,0,0)),(42,(0,-1,0,1,0,-1)),(172,(1,-1,0,0,-1,0)),(32,(1,-1,0,1,-1,-1)),(42,(0,-1,0,-1,0,0)),(8,(0,-1,0,0,0,-1)),(24,(1,-1,0,-1,-1,0)),(10,(0,-1,-1,1,0,0)),(10,(0,-1,-1,-1,0,1)),(346,(0,-1,-1,0,0,0)),(10,(0,-1,-1,1,0,-1)),(42,(1,-1,-1,0,-1,0)),(2,(1,-1,-1,1,-1,-1))]
def typedRow102 : LPoly := [(10,(0,-1,-1,-1,0,0)),(2,(1,-1,-1,-1,-1,0)),(2,(-1,0,1,-1,0,1)),(84,(-1,0,1,0,0,0))]
def SixPartition16R9QRLRaw : LPoly := (typedRow101++typedRow102)
def typedRow103 : LPoly := [(12,(0,0,1,0,0,1)),(102,(0,0,1,1,0,0)),(58,(0,1,0,-1,0,0)),(42,(0,1,0,-1,0,1)),(8,(0,1,0,0,0,-1)),(886,(0,1,0,0,0,0)),(8,(0,1,0,0,0,1)),(42,(0,1,0,1,0,-1)),(42,(0,1,0,1,0,0)),(10,(0,1,1,-1,0,0)),(10,(0,1,1,-1,0,1)),(346,(0,1,1,0,0,0)),(10,(0,1,1,1,0,-1)),(10,(0,1,1,1,0,0)),(2,(1,-1,-1,-1,-1,0)),(42,(1,-1,-1,0,-1,0)),(2,(1,-1,-1,1,-1,-1)),(24,(1,-1,0,-1,-1,0)),(172,(1,-1,0,0,-1,0)),(32,(1,-1,0,1,-1,-1))]
def typedRow104 : LPoly := [(10,(1,0,-1,-1,-1,0)),(84,(1,0,-1,0,0,0)),(12,(1,0,-1,1,-1,-1)),(2,(1,0,-1,1,0,-1))]
def SixPartition16R9QRLVal : LPoly := (typedRow103++typedRow104)

def typedRow105 : LPoly := [(2,(-1,0,1,1,0,-1)),(10,(0,0,1,0,-1,0)),(10,(-1,0,1,-1,0,0)),(98,(-1,0,0,-1,0,1)),(1318,(-1,0,0,0,0,0)),(98,(-1,0,0,1,0,-1)),(200,(0,0,0,0,-1,0)),(40,(0,0,0,1,-1,-1)),(172,(-1,0,0,-1,0,0)),(50,(-1,0,0,0,0,-1)),(40,(0,0,0,0,-1,-1)),(2,(-1,0,-1,-1,0,1)),(80,(-1,0,-1,0,0,0)),(2,(-1,0,-1,1,0,-1)),(10,(0,0,-1,0,-1,0)),(10,(-1,0,-1,-1,0,0)),(8,(-1,-1,0,-1,0,1)),(86,(-1,-1,0,0,0,0)),(8,(-1,-1,0,1,0,-1)),(12,(-1,-1,0,-1,0,0))]
def typedRow106 : LPoly := [(2,(-1,-1,0,0,0,-1)),(24,(0,-1,0,-1,-1,0)),(50,(-1,-1,-1,0,0,0)),(2,(-1,-1,-1,-1,0,0)),(2,(0,-1,-1,-1,-1,0))]
def SixPartition16R9QRRRaw : LPoly := (typedRow105++typedRow106)
def typedRow107 : LPoly := [(200,(0,0,0,0,1,0)),(40,(0,0,0,0,1,1)),(40,(0,0,0,1,-1,-1)),(10,(0,0,1,0,-1,0)),(10,(0,0,1,0,1,0)),(24,(0,1,0,1,1,0)),(2,(0,1,1,1,1,0)),(2,(1,0,-1,-1,0,1)),(10,(1,0,-1,1,0,0)),(98,(1,0,0,-1,0,1)),(1318,(1,0,0,0,0,0)),(50,(1,0,0,0,0,1)),(98,(1,0,0,1,0,-1)),(172,(1,0,0,1,0,0)),(2,(1,0,1,-1,0,1)),(80,(1,0,1,0,0,0)),(2,(1,0,1,1,0,-1)),(10,(1,0,1,1,0,0)),(8,(1,1,0,-1,0,1)),(86,(1,1,0,0,0,0))]
def typedRow108 : LPoly := [(2,(1,1,0,0,0,1)),(8,(1,1,0,1,0,-1)),(12,(1,1,0,1,0,0)),(50,(1,1,1,0,0,0)),(2,(1,1,1,1,0,0))]
def SixPartition16R9QRRVal : LPoly := (typedRow107++typedRow108)

def SixPartition16R9QRRaw : LPoly := SixPartition16R9QRLRaw++SixPartition16R9QRRRaw
def typedRow109 : LPoly := [(200,(0,0,0,0,1,0)),(40,(0,0,0,0,1,1)),(40,(0,0,0,1,-1,-1)),(10,(0,0,1,0,-1,0)),(12,(0,0,1,0,0,1)),(10,(0,0,1,0,1,0)),(102,(0,0,1,1,0,0)),(58,(0,1,0,-1,0,0)),(42,(0,1,0,-1,0,1)),(8,(0,1,0,0,0,-1)),(886,(0,1,0,0,0,0)),(8,(0,1,0,0,0,1)),(42,(0,1,0,1,0,-1)),(42,(0,1,0,1,0,0)),(24,(0,1,0,1,1,0)),(10,(0,1,1,-1,0,0)),(10,(0,1,1,-1,0,1)),(346,(0,1,1,0,0,0)),(10,(0,1,1,1,0,-1)),(10,(0,1,1,1,0,0))]
def typedRow110 : LPoly := [(2,(0,1,1,1,1,0)),(2,(1,-1,-1,-1,-1,0)),(42,(1,-1,-1,0,-1,0)),(2,(1,-1,-1,1,-1,-1)),(24,(1,-1,0,-1,-1,0)),(172,(1,-1,0,0,-1,0)),(32,(1,-1,0,1,-1,-1)),(10,(1,0,-1,-1,-1,0)),(2,(1,0,-1,-1,0,1)),(84,(1,0,-1,0,0,0)),(12,(1,0,-1,1,-1,-1)),(2,(1,0,-1,1,0,-1)),(10,(1,0,-1,1,0,0)),(98,(1,0,0,-1,0,1)),(1318,(1,0,0,0,0,0)),(50,(1,0,0,0,0,1)),(98,(1,0,0,1,0,-1)),(172,(1,0,0,1,0,0)),(2,(1,0,1,-1,0,1)),(80,(1,0,1,0,0,0))]
def typedRow111 : LPoly := [(2,(1,0,1,1,0,-1)),(10,(1,0,1,1,0,0)),(8,(1,1,0,-1,0,1)),(86,(1,1,0,0,0,0)),(2,(1,1,0,0,0,1)),(8,(1,1,0,1,0,-1)),(12,(1,1,0,1,0,0)),(50,(1,1,1,0,0,0)),(2,(1,1,1,1,0,0))]
def SixPartition16R9QRVal : LPoly := (typedRow109++(typedRow110++typedRow111))

def SixPartition16R9QRaw : LPoly := SixPartition16R9QLRaw++SixPartition16R9QRRaw
def typedRow112 : LPoly := [(364,(0,0,0,0,0,1)),(220,(0,0,0,0,1,0)),(40,(0,0,0,0,1,1)),(40,(0,0,0,1,-1,-1)),(1718,(0,0,0,1,0,-1)),(1402,(0,0,0,1,0,0)),(-62,(0,0,0,1,1,0)),(-2,(0,0,1,-1,-1,0)),(102,(0,0,1,-1,0,0)),(124,(0,0,1,-1,0,1)),(10,(0,0,1,0,-1,0)),(12,(0,0,1,0,0,-1)),(2388,(0,0,1,0,0,0)),(12,(0,0,1,0,0,1)),(10,(0,0,1,0,1,0)),(124,(0,0,1,1,0,-1)),(102,(0,0,1,1,0,0)),(-2,(0,0,1,1,1,0)),(58,(0,1,0,-1,0,0)),(42,(0,1,0,-1,0,1))]
def typedRow113 : LPoly := [(-8,(0,1,0,-1,1,1)),(8,(0,1,0,0,0,-1)),(886,(0,1,0,0,0,0)),(8,(0,1,0,0,0,1)),(-48,(0,1,0,0,1,0)),(-10,(0,1,0,0,1,1)),(42,(0,1,0,1,0,-1)),(58,(0,1,0,1,0,0)),(24,(0,1,0,1,1,0)),(10,(0,1,1,-1,0,0)),(10,(0,1,1,-1,0,1)),(366,(0,1,1,0,0,0)),(-10,(0,1,1,0,1,0)),(10,(0,1,1,1,0,-1)),(10,(0,1,1,1,0,0)),(2,(0,1,1,1,1,0)),(2,(1,-1,-1,-1,-1,0)),(42,(1,-1,-1,0,-1,0)),(2,(1,-1,-1,1,-1,-1)),(24,(1,-1,0,-1,-1,0))]
def typedRow114 : LPoly := [(-8,(1,-1,0,0,-1,-1)),(172,(1,-1,0,0,-1,0)),(32,(1,-1,0,1,-1,-1)),(10,(1,0,-1,-1,-1,0)),(2,(1,0,-1,-1,0,1)),(-2,(1,0,-1,0,-1,-1)),(112,(1,0,-1,0,-1,0)),(84,(1,0,-1,0,0,0)),(12,(1,0,-1,1,-1,-1)),(2,(1,0,-1,1,0,-1)),(10,(1,0,-1,1,0,0)),(226,(1,0,0,-1,-1,0)),(98,(1,0,0,-1,0,1)),(-92,(1,0,0,0,-1,-1)),(1258,(1,0,0,0,-1,0)),(1318,(1,0,0,0,0,0)),(50,(1,0,0,0,0,1)),(332,(1,0,0,1,-1,-1)),(98,(1,0,0,1,0,-1)),(300,(1,0,0,1,0,0))]
def typedRow115 : LPoly := [(10,(1,0,1,-1,-1,0)),(2,(1,0,1,-1,0,1)),(-2,(1,0,1,0,-1,-1)),(112,(1,0,1,0,-1,0)),(84,(1,0,1,0,0,0)),(12,(1,0,1,1,-1,-1)),(2,(1,0,1,1,0,-1)),(10,(1,0,1,1,0,0)),(8,(1,1,0,-1,0,1)),(198,(1,1,0,0,0,0)),(2,(1,1,0,0,0,1)),(8,(1,1,0,1,0,-1)),(32,(1,1,0,1,0,0)),(50,(1,1,1,0,0,0)),(2,(1,1,1,1,0,0))]
def SixPartition16R9QVal : LPoly := ((typedRow112++typedRow113)++(typedRow114++typedRow115))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R9PLLLEq : normGapFuel 148 SixPartition16R9PLLLRaw = SixPartition16R9PLLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R9PLLREq : normGapFuel 148 SixPartition16R9PLLRRaw = SixPartition16R9PLLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R9PLLEq : normGapFuel 149 SixPartition16R9PLLRaw = SixPartition16R9PLLVal := by
  change addLP (normGapFuel 148 SixPartition16R9PLLLRaw) (normGapFuel 148 SixPartition16R9PLLRRaw) = SixPartition16R9PLLVal
  rw [SixPartition16R9PLLLEq,SixPartition16R9PLLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R9PLRLEq : normGapFuel 148 SixPartition16R9PLRLRaw = SixPartition16R9PLRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R9PLRREq : normGapFuel 148 SixPartition16R9PLRRRaw = SixPartition16R9PLRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R9PLREq : normGapFuel 149 SixPartition16R9PLRRaw = SixPartition16R9PLRVal := by
  change addLP (normGapFuel 148 SixPartition16R9PLRLRaw) (normGapFuel 148 SixPartition16R9PLRRRaw) = SixPartition16R9PLRVal
  rw [SixPartition16R9PLRLEq,SixPartition16R9PLRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R9PLEq : normGapFuel 150 SixPartition16R9PLRaw = SixPartition16R9PLVal := by
  change addLP (normGapFuel 149 SixPartition16R9PLLRaw) (normGapFuel 149 SixPartition16R9PLRRaw) = SixPartition16R9PLVal
  rw [SixPartition16R9PLLEq,SixPartition16R9PLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R9PRLLEq : normGapFuel 148 SixPartition16R9PRLLRaw = SixPartition16R9PRLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R9PRLREq : normGapFuel 148 SixPartition16R9PRLRRaw = SixPartition16R9PRLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R9PRLEq : normGapFuel 149 SixPartition16R9PRLRaw = SixPartition16R9PRLVal := by
  change addLP (normGapFuel 148 SixPartition16R9PRLLRaw) (normGapFuel 148 SixPartition16R9PRLRRaw) = SixPartition16R9PRLVal
  rw [SixPartition16R9PRLLEq,SixPartition16R9PRLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R9PRRLEq : normGapFuel 148 SixPartition16R9PRRLRaw = SixPartition16R9PRRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R9PRRREq : normGapFuel 148 SixPartition16R9PRRRRaw = SixPartition16R9PRRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R9PRREq : normGapFuel 149 SixPartition16R9PRRRaw = SixPartition16R9PRRVal := by
  change addLP (normGapFuel 148 SixPartition16R9PRRLRaw) (normGapFuel 148 SixPartition16R9PRRRRaw) = SixPartition16R9PRRVal
  rw [SixPartition16R9PRRLEq,SixPartition16R9PRRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R9PREq : normGapFuel 150 SixPartition16R9PRRaw = SixPartition16R9PRVal := by
  change addLP (normGapFuel 149 SixPartition16R9PRLRaw) (normGapFuel 149 SixPartition16R9PRRRaw) = SixPartition16R9PRVal
  rw [SixPartition16R9PRLEq,SixPartition16R9PRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R9PEq : normGapFuel 151 SixPartition16R9PRaw = SixPartition16R9PVal := by
  change addLP (normGapFuel 150 SixPartition16R9PLRaw) (normGapFuel 150 SixPartition16R9PRRaw) = SixPartition16R9PVal
  rw [SixPartition16R9PLEq,SixPartition16R9PREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R9QLLEq : normGapFuel 95 SixPartition16R9QLLRaw = SixPartition16R9QLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R9QLREq : normGapFuel 95 SixPartition16R9QLRRaw = SixPartition16R9QLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R9QLEq : normGapFuel 96 SixPartition16R9QLRaw = SixPartition16R9QLVal := by
  change addLP (normGapFuel 95 SixPartition16R9QLLRaw) (normGapFuel 95 SixPartition16R9QLRRaw) = SixPartition16R9QLVal
  rw [SixPartition16R9QLLEq,SixPartition16R9QLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R9QRLEq : normGapFuel 95 SixPartition16R9QRLRaw = SixPartition16R9QRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R9QRREq : normGapFuel 95 SixPartition16R9QRRRaw = SixPartition16R9QRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R9QREq : normGapFuel 96 SixPartition16R9QRRaw = SixPartition16R9QRVal := by
  change addLP (normGapFuel 95 SixPartition16R9QRLRaw) (normGapFuel 95 SixPartition16R9QRRRaw) = SixPartition16R9QRVal
  rw [SixPartition16R9QRLEq,SixPartition16R9QRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R9QEq : normGapFuel 97 SixPartition16R9QRaw = SixPartition16R9QVal := by
  change addLP (normGapFuel 96 SixPartition16R9QLRaw) (normGapFuel 96 SixPartition16R9QRRaw) = SixPartition16R9QVal
  rw [SixPartition16R9QLEq,SixPartition16R9QREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap16CompRow9 : normGapLP SixGap16Row9=normGapLP (compLP SixGap16CertRow9.1 SixGap16CertRow9.2) := by
  change normGapFuel 151 SixPartition16R9PRaw=normGapFuel 97 SixPartition16R9QRaw
  rw [SixPartition16R9PEq,SixPartition16R9QEq]
  rfl

def typedRow116 : LPoly := [(4,(-1,-1,-1,-1,0,0)),(1,(-1,-1,-1,-1,0,1)),(23,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,1,0,-1)),(13,(-1,-1,0,-1,0,0)),(4,(-1,-1,0,-1,0,1)),(3,(-1,-1,0,0,0,-1)),(38,(-1,-1,0,0,0,0)),(4,(-1,-1,0,1,0,-1)),(6,(-1,0,-1,-1,0,0)),(2,(-1,0,-1,-1,0,1)),(10,(-1,0,-1,-1,1,1)),(1,(-1,0,-1,0,0,-1)),(19,(-1,0,-1,0,0,0)),(35,(-1,0,-1,0,1,0)),(-3,(-1,0,-1,0,1,1)),(2,(-1,0,-1,1,0,-1)),(7,(-1,0,-1,1,1,0)),(65,(-1,0,0,-1,0,0)),(30,(-1,0,0,-1,0,1))]
def typedRow117 : LPoly := [(78,(-1,0,0,-1,1,1)),(24,(-1,0,0,0,0,-1)),(174,(-1,0,0,0,0,0)),(173,(-1,0,0,0,1,0)),(-21,(-1,0,0,0,1,1)),(30,(-1,0,0,1,0,-1)),(44,(-1,0,0,1,1,0)),(6,(-1,0,1,-1,0,0)),(2,(-1,0,1,-1,0,1)),(10,(-1,0,1,-1,1,1)),(1,(-1,0,1,0,0,-1)),(19,(-1,0,1,0,0,0)),(35,(-1,0,1,0,1,0)),(-3,(-1,0,1,0,1,1)),(2,(-1,0,1,1,0,-1)),(7,(-1,0,1,1,1,0)),(13,(-1,1,0,-1,1,1)),(35,(-1,1,0,0,1,0)),(-4,(-1,1,0,0,1,1)),(9,(-1,1,0,1,1,0))]
def typedRow118 : LPoly := [(4,(-1,1,1,-1,1,1)),(20,(-1,1,1,0,1,0)),(-1,(-1,1,1,0,1,1)),(3,(-1,1,1,1,1,0)),(3,(0,-1,-1,-1,-1,0)),(7,(0,-1,-1,-1,0,0)),(5,(0,-1,-1,-1,0,1)),(-1,(0,-1,-1,0,-1,-1)),(-6,(0,-1,-1,0,-1,0)),(1,(0,-1,-1,0,0,-1)),(83,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1)),(-1,(0,-1,-1,1,-1,-1)),(5,(0,-1,-1,1,0,-1)),(7,(0,-1,-1,1,0,0)),(9,(0,-1,0,-1,-1,0)),(16,(0,-1,0,-1,0,0)),(8,(0,-1,0,-1,0,1)),(-7,(0,-1,0,0,-1,-1)),(-9,(0,-1,0,0,-1,0))]
def typedRow119 : LPoly := [(4,(0,-1,0,0,0,-1)),(116,(0,-1,0,0,0,0)),(4,(0,-1,0,0,0,1)),(-4,(0,-1,0,1,-1,-1)),(8,(0,-1,0,1,0,-1)),(16,(0,-1,0,1,0,0)),(-2,(0,0,-1,-1,-1,0)),(29,(0,0,-1,-1,0,0)),(37,(0,0,-1,-1,0,1)),(1,(0,0,-1,-1,1,1)),(1,(0,0,-1,0,-1,-1)),(6,(0,0,-1,0,-1,0)),(9,(0,0,-1,0,0,-1)),(337,(0,0,-1,0,0,0)),(9,(0,0,-1,0,0,1)),(6,(0,0,-1,0,1,0)),(1,(0,0,-1,0,1,1)),(1,(0,0,-1,1,-1,-1)),(37,(0,0,-1,1,0,-1)),(29,(0,0,-1,1,0,0))]
def typedRow120 : LPoly := [(-2,(0,0,-1,1,1,0)),(-10,(0,0,0,-1,-1,0)),(192,(0,0,0,-1,0,0)),(240,(0,0,0,-1,0,1)),(18,(0,0,0,-1,1,1)),(18,(0,0,0,0,-1,-1)),(43,(0,0,0,0,-1,0)),(79,(0,0,0,0,0,-1)),(1736,(0,0,0,0,0,0)),(79,(0,0,0,0,0,1)),(43,(0,0,0,0,1,0)),(18,(0,0,0,0,1,1)),(18,(0,0,0,1,-1,-1)),(240,(0,0,0,1,0,-1)),(192,(0,0,0,1,0,0)),(-10,(0,0,0,1,1,0)),(-2,(0,0,1,-1,-1,0)),(29,(0,0,1,-1,0,0)),(37,(0,0,1,-1,0,1)),(1,(0,0,1,-1,1,1))]
def typedRow121 : LPoly := [(1,(0,0,1,0,-1,-1)),(6,(0,0,1,0,-1,0)),(9,(0,0,1,0,0,-1)),(337,(0,0,1,0,0,0)),(9,(0,0,1,0,0,1)),(6,(0,0,1,0,1,0)),(1,(0,0,1,0,1,1)),(1,(0,0,1,1,-1,-1)),(37,(0,0,1,1,0,-1)),(29,(0,0,1,1,0,0)),(-2,(0,0,1,1,1,0)),(16,(0,1,0,-1,0,0)),(8,(0,1,0,-1,0,1)),(-4,(0,1,0,-1,1,1)),(4,(0,1,0,0,0,-1)),(116,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-9,(0,1,0,0,1,0)),(-7,(0,1,0,0,1,1)),(8,(0,1,0,1,0,-1))]
def typedRow122 : LPoly := [(16,(0,1,0,1,0,0)),(9,(0,1,0,1,1,0)),(7,(0,1,1,-1,0,0)),(5,(0,1,1,-1,0,1)),(-1,(0,1,1,-1,1,1)),(1,(0,1,1,0,0,-1)),(83,(0,1,1,0,0,0)),(1,(0,1,1,0,0,1)),(-6,(0,1,1,0,1,0)),(-1,(0,1,1,0,1,1)),(5,(0,1,1,1,0,-1)),(7,(0,1,1,1,0,0)),(3,(0,1,1,1,1,0)),(3,(1,-1,-1,-1,-1,0)),(-1,(1,-1,-1,0,-1,-1)),(20,(1,-1,-1,0,-1,0)),(4,(1,-1,-1,1,-1,-1)),(9,(1,-1,0,-1,-1,0)),(-4,(1,-1,0,0,-1,-1)),(35,(1,-1,0,0,-1,0))]
def typedRow123 : LPoly := [(13,(1,-1,0,1,-1,-1)),(7,(1,0,-1,-1,-1,0)),(2,(1,0,-1,-1,0,1)),(-3,(1,0,-1,0,-1,-1)),(35,(1,0,-1,0,-1,0)),(19,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(10,(1,0,-1,1,-1,-1)),(2,(1,0,-1,1,0,-1)),(6,(1,0,-1,1,0,0)),(44,(1,0,0,-1,-1,0)),(30,(1,0,0,-1,0,1)),(-21,(1,0,0,0,-1,-1)),(173,(1,0,0,0,-1,0)),(174,(1,0,0,0,0,0)),(24,(1,0,0,0,0,1)),(78,(1,0,0,1,-1,-1)),(30,(1,0,0,1,0,-1)),(65,(1,0,0,1,0,0)),(7,(1,0,1,-1,-1,0))]
def typedRow124 : LPoly := [(2,(1,0,1,-1,0,1)),(-3,(1,0,1,0,-1,-1)),(35,(1,0,1,0,-1,0)),(19,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(10,(1,0,1,1,-1,-1)),(2,(1,0,1,1,0,-1)),(6,(1,0,1,1,0,0)),(4,(1,1,0,-1,0,1)),(38,(1,1,0,0,0,0)),(3,(1,1,0,0,0,1)),(4,(1,1,0,1,0,-1)),(13,(1,1,0,1,0,0)),(1,(1,1,1,-1,0,1)),(23,(1,1,1,0,0,0)),(1,(1,1,1,1,0,-1)),(4,(1,1,1,1,0,0))]
def SixGap16Row10 : LPoly := (((typedRow116++typedRow117)++(typedRow118++typedRow119))++((typedRow120++typedRow121)++(typedRow122++(typedRow123++typedRow124))))
def typedRow125 : CompList := [(42,(1,0,0,0,-1,0),(0,0,0,0,0,-1)),(6,(0,0,0,0,0,1),(-1,0,-1,0,1,0)),(6,(0,0,0,0,0,-1),(1,0,-1,0,-1,0)),(8,(1,0,0,1,-1,-1),(0,-1,0,-1,0,0)),(2,(1,0,0,1,-1,-1),(0,-1,-1,-1,0,0)),(4,(1,0,1,0,-1,0),(-1,0,0,-1,0,0)),(20,(1,0,0,0,-1,0),(-1,0,0,-1,0,0)),(4,(1,0,-1,0,-1,0),(-1,0,0,-1,0,0)),(18,(1,0,0,0,-1,0),(-1,-1,0,0,0,0)),(8,(1,0,0,1,-1,-1),(-1,-1,0,0,0,0)),(12,(1,0,0,1,-1,-1),(-1,-1,0,-1,0,0)),(2,(1,-1,0,0,-1,0),(-1,0,0,0,0,-1)),(12,(0,-1,-1,0,0,0),(0,0,0,0,-1,0)),(2,(1,0,0,1,-1,-1),(-1,-1,-1,0,0,0))]
def typedRow126 : CompList := [(2,(1,-1,-1,0,-1,0),(-1,0,0,0,0,-1))]
def typedRow127 : Residual := [(480,(0,0,0,1,0,-1)),(186,(1,0,0,0,-1,0)),(92,(1,0,0,1,-1,-1)),(384,(0,0,0,-1,0,0)),(50,(0,0,0,0,0,-1)),(88,(1,0,0,-1,-1,0)),(14,(-1,0,-1,1,1,0)),(18,(0,0,-1,0,0,1)),(58,(0,0,-1,1,0,0)),(20,(-1,0,-1,-1,1,1)),(50,(-1,0,-1,0,1,0)),(74,(0,0,-1,-1,0,1)),(674,(0,0,-1,0,0,0)),(74,(0,0,-1,1,0,-1)),(50,(1,0,-1,0,-1,0)),(20,(1,0,-1,1,-1,-1)),(58,(0,0,-1,-1,0,0)),(18,(0,0,-1,0,0,-1)),(14,(1,0,-1,-1,-1,0)),(8,(0,-1,0,0,0,1))]
def typedRow128 : Residual := [(32,(0,-1,0,1,0,0)),(16,(0,-1,0,-1,0,1)),(232,(0,-1,0,0,0,0)),(16,(0,-1,0,1,0,-1)),(66,(1,-1,0,0,-1,0)),(26,(1,-1,0,1,-1,-1)),(16,(0,-1,0,-1,0,0)),(8,(0,-1,0,0,0,-1)),(18,(1,-1,0,-1,-1,0)),(2,(0,-1,-1,0,0,1)),(14,(0,-1,-1,1,0,0)),(10,(0,-1,-1,-1,0,1)),(142,(0,-1,-1,0,0,0)),(10,(0,-1,-1,1,0,-1)),(36,(1,-1,-1,0,-1,0)),(8,(1,-1,-1,1,-1,-1)),(10,(0,-1,-1,-1,0,0)),(2,(0,-1,-1,0,0,-1)),(6,(1,-1,-1,-1,-1,0)),(4,(-1,0,1,-1,0,1))]
def typedRow129 : Residual := [(38,(-1,0,1,0,0,0)),(4,(-1,0,1,1,0,-1)),(12,(0,0,1,0,-1,0)),(2,(0,0,1,1,-1,-1)),(12,(-1,0,1,-1,0,0)),(2,(-1,0,1,0,0,-1)),(2,(0,0,1,0,-1,-1)),(60,(-1,0,0,-1,0,1)),(348,(-1,0,0,0,0,0)),(60,(-1,0,0,1,0,-1)),(62,(0,0,0,0,-1,0)),(36,(0,0,0,1,-1,-1)),(74,(-1,0,0,-1,0,0)),(40,(-1,0,0,0,0,-1)),(36,(0,0,0,0,-1,-1)),(4,(-1,0,-1,-1,0,1)),(38,(-1,0,-1,0,0,0)),(4,(-1,0,-1,1,0,-1)),(12,(0,0,-1,0,-1,0)),(2,(0,0,-1,1,-1,-1))]
def typedRow130 : Residual := [(12,(-1,0,-1,-1,0,0)),(2,(-1,0,-1,0,0,-1)),(2,(0,0,-1,0,-1,-1)),(8,(-1,-1,0,-1,0,1)),(24,(-1,-1,0,0,0,0)),(8,(-1,-1,0,1,0,-1)),(2,(-1,-1,0,-1,0,0)),(6,(-1,-1,0,0,0,-1)),(18,(0,-1,0,-1,-1,0)),(2,(-1,-1,-1,-1,0,1)),(42,(-1,-1,-1,0,0,0)),(2,(-1,-1,-1,1,0,-1)),(8,(-1,-1,-1,-1,0,0)),(6,(0,-1,-1,-1,-1,0))]
def SixGap16CertRow10 : CertRow := ((typedRow125++typedRow126),((typedRow127++typedRow128)++(typedRow129++typedRow130)))
def typedRow131 : LPoly := [(4,(-1,-1,-1,-1,0,0)),(1,(-1,-1,-1,-1,0,1)),(23,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,1,0,-1)),(13,(-1,-1,0,-1,0,0)),(4,(-1,-1,0,-1,0,1)),(3,(-1,-1,0,0,0,-1)),(38,(-1,-1,0,0,0,0)),(4,(-1,-1,0,1,0,-1)),(6,(-1,0,-1,-1,0,0)),(2,(-1,0,-1,-1,0,1)),(10,(-1,0,-1,-1,1,1)),(1,(-1,0,-1,0,0,-1)),(19,(-1,0,-1,0,0,0)),(35,(-1,0,-1,0,1,0)),(-3,(-1,0,-1,0,1,1)),(2,(-1,0,-1,1,0,-1)),(7,(-1,0,-1,1,1,0)),(65,(-1,0,0,-1,0,0)),(30,(-1,0,0,-1,0,1))]
def typedRow132 : LPoly := [(78,(-1,0,0,-1,1,1)),(24,(-1,0,0,0,0,-1))]
def SixPartition16R10PLLLRaw : LPoly := (typedRow131++typedRow132)
def typedRow133 : LPoly := [(24,(1,0,0,0,0,1)),(78,(1,0,0,1,-1,-1)),(30,(1,0,0,1,0,-1)),(65,(1,0,0,1,0,0)),(7,(1,0,1,-1,-1,0)),(2,(1,0,1,-1,0,1)),(-3,(1,0,1,0,-1,-1)),(35,(1,0,1,0,-1,0)),(19,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(10,(1,0,1,1,-1,-1)),(2,(1,0,1,1,0,-1)),(6,(1,0,1,1,0,0)),(4,(1,1,0,-1,0,1)),(38,(1,1,0,0,0,0)),(3,(1,1,0,0,0,1)),(4,(1,1,0,1,0,-1)),(13,(1,1,0,1,0,0)),(1,(1,1,1,-1,0,1)),(23,(1,1,1,0,0,0))]
def typedRow134 : LPoly := [(1,(1,1,1,1,0,-1)),(4,(1,1,1,1,0,0))]
def SixPartition16R10PLLLVal : LPoly := (typedRow133++typedRow134)

def typedRow135 : LPoly := [(174,(-1,0,0,0,0,0)),(173,(-1,0,0,0,1,0)),(-21,(-1,0,0,0,1,1)),(30,(-1,0,0,1,0,-1)),(44,(-1,0,0,1,1,0)),(6,(-1,0,1,-1,0,0)),(2,(-1,0,1,-1,0,1)),(10,(-1,0,1,-1,1,1)),(1,(-1,0,1,0,0,-1)),(19,(-1,0,1,0,0,0)),(35,(-1,0,1,0,1,0)),(-3,(-1,0,1,0,1,1)),(2,(-1,0,1,1,0,-1)),(7,(-1,0,1,1,1,0)),(13,(-1,1,0,-1,1,1)),(35,(-1,1,0,0,1,0)),(-4,(-1,1,0,0,1,1)),(9,(-1,1,0,1,1,0)),(4,(-1,1,1,-1,1,1)),(20,(-1,1,1,0,1,0))]
def typedRow136 : LPoly := [(-1,(-1,1,1,0,1,1)),(3,(-1,1,1,1,1,0))]
def SixPartition16R10PLLRRaw : LPoly := (typedRow135++typedRow136)
def typedRow137 : LPoly := [(3,(1,-1,-1,-1,-1,0)),(-1,(1,-1,-1,0,-1,-1)),(20,(1,-1,-1,0,-1,0)),(4,(1,-1,-1,1,-1,-1)),(9,(1,-1,0,-1,-1,0)),(-4,(1,-1,0,0,-1,-1)),(35,(1,-1,0,0,-1,0)),(13,(1,-1,0,1,-1,-1)),(7,(1,0,-1,-1,-1,0)),(2,(1,0,-1,-1,0,1)),(-3,(1,0,-1,0,-1,-1)),(35,(1,0,-1,0,-1,0)),(19,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(10,(1,0,-1,1,-1,-1)),(2,(1,0,-1,1,0,-1)),(6,(1,0,-1,1,0,0)),(44,(1,0,0,-1,-1,0)),(30,(1,0,0,-1,0,1)),(-21,(1,0,0,0,-1,-1))]
def typedRow138 : LPoly := [(173,(1,0,0,0,-1,0)),(174,(1,0,0,0,0,0))]
def SixPartition16R10PLLRVal : LPoly := (typedRow137++typedRow138)

def SixPartition16R10PLLRaw : LPoly := SixPartition16R10PLLLRaw++SixPartition16R10PLLRRaw
def typedRow139 : LPoly := [(3,(1,-1,-1,-1,-1,0)),(-1,(1,-1,-1,0,-1,-1)),(20,(1,-1,-1,0,-1,0)),(4,(1,-1,-1,1,-1,-1)),(9,(1,-1,0,-1,-1,0)),(-4,(1,-1,0,0,-1,-1)),(35,(1,-1,0,0,-1,0)),(13,(1,-1,0,1,-1,-1)),(7,(1,0,-1,-1,-1,0)),(2,(1,0,-1,-1,0,1)),(-3,(1,0,-1,0,-1,-1)),(35,(1,0,-1,0,-1,0)),(19,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(10,(1,0,-1,1,-1,-1)),(2,(1,0,-1,1,0,-1)),(6,(1,0,-1,1,0,0)),(44,(1,0,0,-1,-1,0)),(30,(1,0,0,-1,0,1)),(-21,(1,0,0,0,-1,-1))]
def typedRow140 : LPoly := [(173,(1,0,0,0,-1,0)),(174,(1,0,0,0,0,0)),(24,(1,0,0,0,0,1)),(78,(1,0,0,1,-1,-1)),(30,(1,0,0,1,0,-1)),(65,(1,0,0,1,0,0)),(7,(1,0,1,-1,-1,0)),(2,(1,0,1,-1,0,1)),(-3,(1,0,1,0,-1,-1)),(35,(1,0,1,0,-1,0)),(19,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(10,(1,0,1,1,-1,-1)),(2,(1,0,1,1,0,-1)),(6,(1,0,1,1,0,0)),(4,(1,1,0,-1,0,1)),(38,(1,1,0,0,0,0)),(3,(1,1,0,0,0,1)),(4,(1,1,0,1,0,-1)),(13,(1,1,0,1,0,0))]
def typedRow141 : LPoly := [(1,(1,1,1,-1,0,1)),(23,(1,1,1,0,0,0)),(1,(1,1,1,1,0,-1)),(4,(1,1,1,1,0,0))]
def SixPartition16R10PLLVal : LPoly := (typedRow139++(typedRow140++typedRow141))

def typedRow142 : LPoly := [(3,(0,-1,-1,-1,-1,0)),(7,(0,-1,-1,-1,0,0)),(5,(0,-1,-1,-1,0,1)),(-1,(0,-1,-1,0,-1,-1)),(-6,(0,-1,-1,0,-1,0)),(1,(0,-1,-1,0,0,-1)),(83,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1)),(-1,(0,-1,-1,1,-1,-1)),(5,(0,-1,-1,1,0,-1)),(7,(0,-1,-1,1,0,0)),(9,(0,-1,0,-1,-1,0)),(16,(0,-1,0,-1,0,0)),(8,(0,-1,0,-1,0,1)),(-7,(0,-1,0,0,-1,-1)),(-9,(0,-1,0,0,-1,0)),(4,(0,-1,0,0,0,-1)),(116,(0,-1,0,0,0,0)),(4,(0,-1,0,0,0,1)),(-4,(0,-1,0,1,-1,-1))]
def typedRow143 : LPoly := [(8,(0,-1,0,1,0,-1)),(16,(0,-1,0,1,0,0))]
def SixPartition16R10PLRLRaw : LPoly := (typedRow142++typedRow143)
def typedRow144 : LPoly := [(16,(0,1,0,-1,0,0)),(8,(0,1,0,-1,0,1)),(-4,(0,1,0,-1,1,1)),(4,(0,1,0,0,0,-1)),(116,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-9,(0,1,0,0,1,0)),(-7,(0,1,0,0,1,1)),(8,(0,1,0,1,0,-1)),(16,(0,1,0,1,0,0)),(9,(0,1,0,1,1,0)),(7,(0,1,1,-1,0,0)),(5,(0,1,1,-1,0,1)),(-1,(0,1,1,-1,1,1)),(1,(0,1,1,0,0,-1)),(83,(0,1,1,0,0,0)),(1,(0,1,1,0,0,1)),(-6,(0,1,1,0,1,0)),(-1,(0,1,1,0,1,1)),(5,(0,1,1,1,0,-1))]
def typedRow145 : LPoly := [(7,(0,1,1,1,0,0)),(3,(0,1,1,1,1,0))]
def SixPartition16R10PLRLVal : LPoly := (typedRow144++typedRow145)

def typedRow146 : LPoly := [(-2,(0,0,-1,-1,-1,0)),(29,(0,0,-1,-1,0,0)),(37,(0,0,-1,-1,0,1)),(1,(0,0,-1,-1,1,1)),(1,(0,0,-1,0,-1,-1)),(6,(0,0,-1,0,-1,0)),(9,(0,0,-1,0,0,-1)),(337,(0,0,-1,0,0,0)),(9,(0,0,-1,0,0,1)),(6,(0,0,-1,0,1,0)),(1,(0,0,-1,0,1,1)),(1,(0,0,-1,1,-1,-1)),(37,(0,0,-1,1,0,-1)),(29,(0,0,-1,1,0,0)),(-2,(0,0,-1,1,1,0)),(-10,(0,0,0,-1,-1,0)),(192,(0,0,0,-1,0,0)),(240,(0,0,0,-1,0,1)),(18,(0,0,0,-1,1,1)),(18,(0,0,0,0,-1,-1))]
def typedRow147 : LPoly := [(43,(0,0,0,0,-1,0)),(79,(0,0,0,0,0,-1))]
def SixPartition16R10PLRRRaw : LPoly := (typedRow146++typedRow147)
def typedRow148 : LPoly := [(79,(0,0,0,0,0,1)),(43,(0,0,0,0,1,0)),(18,(0,0,0,0,1,1)),(18,(0,0,0,1,-1,-1)),(240,(0,0,0,1,0,-1)),(192,(0,0,0,1,0,0)),(-10,(0,0,0,1,1,0)),(-2,(0,0,1,-1,-1,0)),(29,(0,0,1,-1,0,0)),(37,(0,0,1,-1,0,1)),(1,(0,0,1,-1,1,1)),(1,(0,0,1,0,-1,-1)),(6,(0,0,1,0,-1,0)),(9,(0,0,1,0,0,-1)),(337,(0,0,1,0,0,0)),(9,(0,0,1,0,0,1)),(6,(0,0,1,0,1,0)),(1,(0,0,1,0,1,1)),(1,(0,0,1,1,-1,-1)),(37,(0,0,1,1,0,-1))]
def typedRow149 : LPoly := [(29,(0,0,1,1,0,0)),(-2,(0,0,1,1,1,0))]
def SixPartition16R10PLRRVal : LPoly := (typedRow148++typedRow149)

def SixPartition16R10PLRRaw : LPoly := SixPartition16R10PLRLRaw++SixPartition16R10PLRRRaw
def typedRow150 : LPoly := [(79,(0,0,0,0,0,1)),(43,(0,0,0,0,1,0)),(18,(0,0,0,0,1,1)),(18,(0,0,0,1,-1,-1)),(240,(0,0,0,1,0,-1)),(192,(0,0,0,1,0,0)),(-10,(0,0,0,1,1,0)),(-2,(0,0,1,-1,-1,0)),(29,(0,0,1,-1,0,0)),(37,(0,0,1,-1,0,1)),(1,(0,0,1,-1,1,1)),(1,(0,0,1,0,-1,-1)),(6,(0,0,1,0,-1,0)),(9,(0,0,1,0,0,-1)),(337,(0,0,1,0,0,0)),(9,(0,0,1,0,0,1)),(6,(0,0,1,0,1,0)),(1,(0,0,1,0,1,1)),(1,(0,0,1,1,-1,-1)),(37,(0,0,1,1,0,-1))]
def typedRow151 : LPoly := [(29,(0,0,1,1,0,0)),(-2,(0,0,1,1,1,0)),(16,(0,1,0,-1,0,0)),(8,(0,1,0,-1,0,1)),(-4,(0,1,0,-1,1,1)),(4,(0,1,0,0,0,-1)),(116,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-9,(0,1,0,0,1,0)),(-7,(0,1,0,0,1,1)),(8,(0,1,0,1,0,-1)),(16,(0,1,0,1,0,0)),(9,(0,1,0,1,1,0)),(7,(0,1,1,-1,0,0)),(5,(0,1,1,-1,0,1)),(-1,(0,1,1,-1,1,1)),(1,(0,1,1,0,0,-1)),(83,(0,1,1,0,0,0)),(1,(0,1,1,0,0,1)),(-6,(0,1,1,0,1,0))]
def typedRow152 : LPoly := [(-1,(0,1,1,0,1,1)),(5,(0,1,1,1,0,-1)),(7,(0,1,1,1,0,0)),(3,(0,1,1,1,1,0))]
def SixPartition16R10PLRVal : LPoly := (typedRow150++(typedRow151++typedRow152))

def SixPartition16R10PLRaw : LPoly := SixPartition16R10PLLRaw++SixPartition16R10PLRRaw
def typedRow153 : LPoly := [(79,(0,0,0,0,0,1)),(43,(0,0,0,0,1,0)),(18,(0,0,0,0,1,1)),(18,(0,0,0,1,-1,-1)),(240,(0,0,0,1,0,-1)),(192,(0,0,0,1,0,0)),(-10,(0,0,0,1,1,0)),(-2,(0,0,1,-1,-1,0)),(29,(0,0,1,-1,0,0)),(37,(0,0,1,-1,0,1)),(1,(0,0,1,-1,1,1)),(1,(0,0,1,0,-1,-1)),(6,(0,0,1,0,-1,0)),(9,(0,0,1,0,0,-1)),(337,(0,0,1,0,0,0)),(9,(0,0,1,0,0,1)),(6,(0,0,1,0,1,0)),(1,(0,0,1,0,1,1)),(1,(0,0,1,1,-1,-1)),(37,(0,0,1,1,0,-1))]
def typedRow154 : LPoly := [(29,(0,0,1,1,0,0)),(-2,(0,0,1,1,1,0)),(16,(0,1,0,-1,0,0)),(8,(0,1,0,-1,0,1)),(-4,(0,1,0,-1,1,1)),(4,(0,1,0,0,0,-1)),(116,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-9,(0,1,0,0,1,0)),(-7,(0,1,0,0,1,1)),(8,(0,1,0,1,0,-1)),(16,(0,1,0,1,0,0)),(9,(0,1,0,1,1,0)),(7,(0,1,1,-1,0,0)),(5,(0,1,1,-1,0,1)),(-1,(0,1,1,-1,1,1)),(1,(0,1,1,0,0,-1)),(83,(0,1,1,0,0,0)),(1,(0,1,1,0,0,1)),(-6,(0,1,1,0,1,0))]
def typedRow155 : LPoly := [(-1,(0,1,1,0,1,1)),(5,(0,1,1,1,0,-1)),(7,(0,1,1,1,0,0)),(3,(0,1,1,1,1,0)),(3,(1,-1,-1,-1,-1,0)),(-1,(1,-1,-1,0,-1,-1)),(20,(1,-1,-1,0,-1,0)),(4,(1,-1,-1,1,-1,-1)),(9,(1,-1,0,-1,-1,0)),(-4,(1,-1,0,0,-1,-1)),(35,(1,-1,0,0,-1,0)),(13,(1,-1,0,1,-1,-1)),(7,(1,0,-1,-1,-1,0)),(2,(1,0,-1,-1,0,1)),(-3,(1,0,-1,0,-1,-1)),(35,(1,0,-1,0,-1,0)),(19,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(10,(1,0,-1,1,-1,-1)),(2,(1,0,-1,1,0,-1))]
def typedRow156 : LPoly := [(6,(1,0,-1,1,0,0)),(44,(1,0,0,-1,-1,0)),(30,(1,0,0,-1,0,1)),(-21,(1,0,0,0,-1,-1)),(173,(1,0,0,0,-1,0)),(174,(1,0,0,0,0,0)),(24,(1,0,0,0,0,1)),(78,(1,0,0,1,-1,-1)),(30,(1,0,0,1,0,-1)),(65,(1,0,0,1,0,0)),(7,(1,0,1,-1,-1,0)),(2,(1,0,1,-1,0,1)),(-3,(1,0,1,0,-1,-1)),(35,(1,0,1,0,-1,0)),(19,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(10,(1,0,1,1,-1,-1)),(2,(1,0,1,1,0,-1)),(6,(1,0,1,1,0,0)),(4,(1,1,0,-1,0,1))]
def typedRow157 : LPoly := [(38,(1,1,0,0,0,0)),(3,(1,1,0,0,0,1)),(4,(1,1,0,1,0,-1)),(13,(1,1,0,1,0,0)),(1,(1,1,1,-1,0,1)),(23,(1,1,1,0,0,0)),(1,(1,1,1,1,0,-1)),(4,(1,1,1,1,0,0))]
def SixPartition16R10PLVal : LPoly := ((typedRow153++typedRow154)++(typedRow155++(typedRow156++typedRow157)))

def typedRow158 : LPoly := [(1736,(0,0,0,0,0,0)),(79,(0,0,0,0,0,1)),(43,(0,0,0,0,1,0)),(18,(0,0,0,0,1,1)),(18,(0,0,0,1,-1,-1)),(240,(0,0,0,1,0,-1)),(192,(0,0,0,1,0,0)),(-10,(0,0,0,1,1,0)),(-2,(0,0,1,-1,-1,0)),(29,(0,0,1,-1,0,0)),(37,(0,0,1,-1,0,1)),(1,(0,0,1,-1,1,1)),(1,(0,0,1,0,-1,-1)),(6,(0,0,1,0,-1,0)),(9,(0,0,1,0,0,-1)),(337,(0,0,1,0,0,0)),(9,(0,0,1,0,0,1)),(6,(0,0,1,0,1,0)),(1,(0,0,1,0,1,1)),(1,(0,0,1,1,-1,-1))]
def typedRow159 : LPoly := [(37,(0,0,1,1,0,-1)),(29,(0,0,1,1,0,0))]
def SixPartition16R10PRLLRaw : LPoly := (typedRow158++typedRow159)
def typedRow160 : LPoly := [(79,(0,0,0,0,0,1)),(43,(0,0,0,0,1,0)),(18,(0,0,0,0,1,1)),(18,(0,0,0,1,-1,-1)),(240,(0,0,0,1,0,-1)),(192,(0,0,0,1,0,0)),(-10,(0,0,0,1,1,0)),(-2,(0,0,1,-1,-1,0)),(29,(0,0,1,-1,0,0)),(37,(0,0,1,-1,0,1)),(1,(0,0,1,-1,1,1)),(1,(0,0,1,0,-1,-1)),(6,(0,0,1,0,-1,0)),(9,(0,0,1,0,0,-1)),(337,(0,0,1,0,0,0)),(9,(0,0,1,0,0,1)),(6,(0,0,1,0,1,0)),(1,(0,0,1,0,1,1)),(1,(0,0,1,1,-1,-1)),(37,(0,0,1,1,0,-1))]
def typedRow161 : LPoly := [(29,(0,0,1,1,0,0))]
def SixPartition16R10PRLLVal : LPoly := (typedRow160++typedRow161)

def typedRow162 : LPoly := [(-2,(0,0,1,1,1,0)),(16,(0,1,0,-1,0,0)),(8,(0,1,0,-1,0,1)),(-4,(0,1,0,-1,1,1)),(4,(0,1,0,0,0,-1)),(116,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-9,(0,1,0,0,1,0)),(-7,(0,1,0,0,1,1)),(8,(0,1,0,1,0,-1)),(16,(0,1,0,1,0,0)),(9,(0,1,0,1,1,0)),(7,(0,1,1,-1,0,0)),(5,(0,1,1,-1,0,1)),(-1,(0,1,1,-1,1,1)),(1,(0,1,1,0,0,-1)),(83,(0,1,1,0,0,0)),(1,(0,1,1,0,0,1)),(-6,(0,1,1,0,1,0)),(-1,(0,1,1,0,1,1))]
def typedRow163 : LPoly := [(5,(0,1,1,1,0,-1)),(7,(0,1,1,1,0,0))]
def SixPartition16R10PRLRRaw : LPoly := (typedRow162++typedRow163)
def typedRow164 : LPoly := [(-2,(0,0,1,1,1,0)),(16,(0,1,0,-1,0,0)),(8,(0,1,0,-1,0,1)),(-4,(0,1,0,-1,1,1)),(4,(0,1,0,0,0,-1)),(116,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-9,(0,1,0,0,1,0)),(-7,(0,1,0,0,1,1)),(8,(0,1,0,1,0,-1)),(16,(0,1,0,1,0,0)),(9,(0,1,0,1,1,0)),(7,(0,1,1,-1,0,0)),(5,(0,1,1,-1,0,1)),(-1,(0,1,1,-1,1,1)),(1,(0,1,1,0,0,-1)),(83,(0,1,1,0,0,0)),(1,(0,1,1,0,0,1)),(-6,(0,1,1,0,1,0)),(-1,(0,1,1,0,1,1))]
def typedRow165 : LPoly := [(5,(0,1,1,1,0,-1)),(7,(0,1,1,1,0,0))]
def SixPartition16R10PRLRVal : LPoly := (typedRow164++typedRow165)

def SixPartition16R10PRLRaw : LPoly := SixPartition16R10PRLLRaw++SixPartition16R10PRLRRaw
def typedRow166 : LPoly := [(79,(0,0,0,0,0,1)),(43,(0,0,0,0,1,0)),(18,(0,0,0,0,1,1)),(18,(0,0,0,1,-1,-1)),(240,(0,0,0,1,0,-1)),(192,(0,0,0,1,0,0)),(-10,(0,0,0,1,1,0)),(-2,(0,0,1,-1,-1,0)),(29,(0,0,1,-1,0,0)),(37,(0,0,1,-1,0,1)),(1,(0,0,1,-1,1,1)),(1,(0,0,1,0,-1,-1)),(6,(0,0,1,0,-1,0)),(9,(0,0,1,0,0,-1)),(337,(0,0,1,0,0,0)),(9,(0,0,1,0,0,1)),(6,(0,0,1,0,1,0)),(1,(0,0,1,0,1,1)),(1,(0,0,1,1,-1,-1)),(37,(0,0,1,1,0,-1))]
def typedRow167 : LPoly := [(29,(0,0,1,1,0,0)),(-2,(0,0,1,1,1,0)),(16,(0,1,0,-1,0,0)),(8,(0,1,0,-1,0,1)),(-4,(0,1,0,-1,1,1)),(4,(0,1,0,0,0,-1)),(116,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-9,(0,1,0,0,1,0)),(-7,(0,1,0,0,1,1)),(8,(0,1,0,1,0,-1)),(16,(0,1,0,1,0,0)),(9,(0,1,0,1,1,0)),(7,(0,1,1,-1,0,0)),(5,(0,1,1,-1,0,1)),(-1,(0,1,1,-1,1,1)),(1,(0,1,1,0,0,-1)),(83,(0,1,1,0,0,0)),(1,(0,1,1,0,0,1)),(-6,(0,1,1,0,1,0))]
def typedRow168 : LPoly := [(-1,(0,1,1,0,1,1)),(5,(0,1,1,1,0,-1)),(7,(0,1,1,1,0,0))]
def SixPartition16R10PRLVal : LPoly := (typedRow166++(typedRow167++typedRow168))

def typedRow169 : LPoly := [(3,(0,1,1,1,1,0)),(3,(1,-1,-1,-1,-1,0)),(-1,(1,-1,-1,0,-1,-1)),(20,(1,-1,-1,0,-1,0)),(4,(1,-1,-1,1,-1,-1)),(9,(1,-1,0,-1,-1,0)),(-4,(1,-1,0,0,-1,-1)),(35,(1,-1,0,0,-1,0)),(13,(1,-1,0,1,-1,-1)),(7,(1,0,-1,-1,-1,0)),(2,(1,0,-1,-1,0,1)),(-3,(1,0,-1,0,-1,-1)),(35,(1,0,-1,0,-1,0)),(19,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(10,(1,0,-1,1,-1,-1)),(2,(1,0,-1,1,0,-1)),(6,(1,0,-1,1,0,0)),(44,(1,0,0,-1,-1,0)),(30,(1,0,0,-1,0,1))]
def typedRow170 : LPoly := [(-21,(1,0,0,0,-1,-1)),(173,(1,0,0,0,-1,0))]
def SixPartition16R10PRRLRaw : LPoly := (typedRow169++typedRow170)
def typedRow171 : LPoly := [(3,(0,1,1,1,1,0)),(3,(1,-1,-1,-1,-1,0)),(-1,(1,-1,-1,0,-1,-1)),(20,(1,-1,-1,0,-1,0)),(4,(1,-1,-1,1,-1,-1)),(9,(1,-1,0,-1,-1,0)),(-4,(1,-1,0,0,-1,-1)),(35,(1,-1,0,0,-1,0)),(13,(1,-1,0,1,-1,-1)),(7,(1,0,-1,-1,-1,0)),(2,(1,0,-1,-1,0,1)),(-3,(1,0,-1,0,-1,-1)),(35,(1,0,-1,0,-1,0)),(19,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(10,(1,0,-1,1,-1,-1)),(2,(1,0,-1,1,0,-1)),(6,(1,0,-1,1,0,0)),(44,(1,0,0,-1,-1,0)),(30,(1,0,0,-1,0,1))]
def typedRow172 : LPoly := [(-21,(1,0,0,0,-1,-1)),(173,(1,0,0,0,-1,0))]
def SixPartition16R10PRRLVal : LPoly := (typedRow171++typedRow172)

def typedRow173 : LPoly := [(174,(1,0,0,0,0,0)),(24,(1,0,0,0,0,1)),(78,(1,0,0,1,-1,-1)),(30,(1,0,0,1,0,-1)),(65,(1,0,0,1,0,0)),(7,(1,0,1,-1,-1,0)),(2,(1,0,1,-1,0,1)),(-3,(1,0,1,0,-1,-1)),(35,(1,0,1,0,-1,0)),(19,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(10,(1,0,1,1,-1,-1)),(2,(1,0,1,1,0,-1)),(6,(1,0,1,1,0,0)),(4,(1,1,0,-1,0,1)),(38,(1,1,0,0,0,0)),(3,(1,1,0,0,0,1)),(4,(1,1,0,1,0,-1)),(13,(1,1,0,1,0,0)),(1,(1,1,1,-1,0,1))]
def typedRow174 : LPoly := [(23,(1,1,1,0,0,0)),(1,(1,1,1,1,0,-1)),(4,(1,1,1,1,0,0))]
def SixPartition16R10PRRRRaw : LPoly := (typedRow173++typedRow174)
def typedRow175 : LPoly := [(174,(1,0,0,0,0,0)),(24,(1,0,0,0,0,1)),(78,(1,0,0,1,-1,-1)),(30,(1,0,0,1,0,-1)),(65,(1,0,0,1,0,0)),(7,(1,0,1,-1,-1,0)),(2,(1,0,1,-1,0,1)),(-3,(1,0,1,0,-1,-1)),(35,(1,0,1,0,-1,0)),(19,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(10,(1,0,1,1,-1,-1)),(2,(1,0,1,1,0,-1)),(6,(1,0,1,1,0,0)),(4,(1,1,0,-1,0,1)),(38,(1,1,0,0,0,0)),(3,(1,1,0,0,0,1)),(4,(1,1,0,1,0,-1)),(13,(1,1,0,1,0,0)),(1,(1,1,1,-1,0,1))]
def typedRow176 : LPoly := [(23,(1,1,1,0,0,0)),(1,(1,1,1,1,0,-1)),(4,(1,1,1,1,0,0))]
def SixPartition16R10PRRRVal : LPoly := (typedRow175++typedRow176)

def SixPartition16R10PRRRaw : LPoly := SixPartition16R10PRRLRaw++SixPartition16R10PRRRRaw
def typedRow177 : LPoly := [(3,(0,1,1,1,1,0)),(3,(1,-1,-1,-1,-1,0)),(-1,(1,-1,-1,0,-1,-1)),(20,(1,-1,-1,0,-1,0)),(4,(1,-1,-1,1,-1,-1)),(9,(1,-1,0,-1,-1,0)),(-4,(1,-1,0,0,-1,-1)),(35,(1,-1,0,0,-1,0)),(13,(1,-1,0,1,-1,-1)),(7,(1,0,-1,-1,-1,0)),(2,(1,0,-1,-1,0,1)),(-3,(1,0,-1,0,-1,-1)),(35,(1,0,-1,0,-1,0)),(19,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(10,(1,0,-1,1,-1,-1)),(2,(1,0,-1,1,0,-1)),(6,(1,0,-1,1,0,0)),(44,(1,0,0,-1,-1,0)),(30,(1,0,0,-1,0,1))]
def typedRow178 : LPoly := [(-21,(1,0,0,0,-1,-1)),(173,(1,0,0,0,-1,0)),(174,(1,0,0,0,0,0)),(24,(1,0,0,0,0,1)),(78,(1,0,0,1,-1,-1)),(30,(1,0,0,1,0,-1)),(65,(1,0,0,1,0,0)),(7,(1,0,1,-1,-1,0)),(2,(1,0,1,-1,0,1)),(-3,(1,0,1,0,-1,-1)),(35,(1,0,1,0,-1,0)),(19,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(10,(1,0,1,1,-1,-1)),(2,(1,0,1,1,0,-1)),(6,(1,0,1,1,0,0)),(4,(1,1,0,-1,0,1)),(38,(1,1,0,0,0,0)),(3,(1,1,0,0,0,1)),(4,(1,1,0,1,0,-1))]
def typedRow179 : LPoly := [(13,(1,1,0,1,0,0)),(1,(1,1,1,-1,0,1)),(23,(1,1,1,0,0,0)),(1,(1,1,1,1,0,-1)),(4,(1,1,1,1,0,0))]
def SixPartition16R10PRRVal : LPoly := (typedRow177++(typedRow178++typedRow179))

def SixPartition16R10PRRaw : LPoly := SixPartition16R10PRLRaw++SixPartition16R10PRRRaw
def typedRow180 : LPoly := [(79,(0,0,0,0,0,1)),(43,(0,0,0,0,1,0)),(18,(0,0,0,0,1,1)),(18,(0,0,0,1,-1,-1)),(240,(0,0,0,1,0,-1)),(192,(0,0,0,1,0,0)),(-10,(0,0,0,1,1,0)),(-2,(0,0,1,-1,-1,0)),(29,(0,0,1,-1,0,0)),(37,(0,0,1,-1,0,1)),(1,(0,0,1,-1,1,1)),(1,(0,0,1,0,-1,-1)),(6,(0,0,1,0,-1,0)),(9,(0,0,1,0,0,-1)),(337,(0,0,1,0,0,0)),(9,(0,0,1,0,0,1)),(6,(0,0,1,0,1,0)),(1,(0,0,1,0,1,1)),(1,(0,0,1,1,-1,-1)),(37,(0,0,1,1,0,-1))]
def typedRow181 : LPoly := [(29,(0,0,1,1,0,0)),(-2,(0,0,1,1,1,0)),(16,(0,1,0,-1,0,0)),(8,(0,1,0,-1,0,1)),(-4,(0,1,0,-1,1,1)),(4,(0,1,0,0,0,-1)),(116,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-9,(0,1,0,0,1,0)),(-7,(0,1,0,0,1,1)),(8,(0,1,0,1,0,-1)),(16,(0,1,0,1,0,0)),(9,(0,1,0,1,1,0)),(7,(0,1,1,-1,0,0)),(5,(0,1,1,-1,0,1)),(-1,(0,1,1,-1,1,1)),(1,(0,1,1,0,0,-1)),(83,(0,1,1,0,0,0)),(1,(0,1,1,0,0,1)),(-6,(0,1,1,0,1,0))]
def typedRow182 : LPoly := [(-1,(0,1,1,0,1,1)),(5,(0,1,1,1,0,-1)),(7,(0,1,1,1,0,0)),(3,(0,1,1,1,1,0)),(3,(1,-1,-1,-1,-1,0)),(-1,(1,-1,-1,0,-1,-1)),(20,(1,-1,-1,0,-1,0)),(4,(1,-1,-1,1,-1,-1)),(9,(1,-1,0,-1,-1,0)),(-4,(1,-1,0,0,-1,-1)),(35,(1,-1,0,0,-1,0)),(13,(1,-1,0,1,-1,-1)),(7,(1,0,-1,-1,-1,0)),(2,(1,0,-1,-1,0,1)),(-3,(1,0,-1,0,-1,-1)),(35,(1,0,-1,0,-1,0)),(19,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(10,(1,0,-1,1,-1,-1)),(2,(1,0,-1,1,0,-1))]
def typedRow183 : LPoly := [(6,(1,0,-1,1,0,0)),(44,(1,0,0,-1,-1,0)),(30,(1,0,0,-1,0,1)),(-21,(1,0,0,0,-1,-1)),(173,(1,0,0,0,-1,0)),(174,(1,0,0,0,0,0)),(24,(1,0,0,0,0,1)),(78,(1,0,0,1,-1,-1)),(30,(1,0,0,1,0,-1)),(65,(1,0,0,1,0,0)),(7,(1,0,1,-1,-1,0)),(2,(1,0,1,-1,0,1)),(-3,(1,0,1,0,-1,-1)),(35,(1,0,1,0,-1,0)),(19,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(10,(1,0,1,1,-1,-1)),(2,(1,0,1,1,0,-1)),(6,(1,0,1,1,0,0)),(4,(1,1,0,-1,0,1))]
def typedRow184 : LPoly := [(38,(1,1,0,0,0,0)),(3,(1,1,0,0,0,1)),(4,(1,1,0,1,0,-1)),(13,(1,1,0,1,0,0)),(1,(1,1,1,-1,0,1)),(23,(1,1,1,0,0,0)),(1,(1,1,1,1,0,-1)),(4,(1,1,1,1,0,0))]
def SixPartition16R10PRVal : LPoly := ((typedRow180++typedRow181)++(typedRow182++(typedRow183++typedRow184)))

def SixPartition16R10PRaw : LPoly := SixPartition16R10PLRaw++SixPartition16R10PRRaw
def typedRow185 : LPoly := [(158,(0,0,0,0,0,1)),(86,(0,0,0,0,1,0)),(36,(0,0,0,0,1,1)),(36,(0,0,0,1,-1,-1)),(480,(0,0,0,1,0,-1)),(384,(0,0,0,1,0,0)),(-20,(0,0,0,1,1,0)),(-4,(0,0,1,-1,-1,0)),(58,(0,0,1,-1,0,0)),(74,(0,0,1,-1,0,1)),(2,(0,0,1,-1,1,1)),(2,(0,0,1,0,-1,-1)),(12,(0,0,1,0,-1,0)),(18,(0,0,1,0,0,-1)),(674,(0,0,1,0,0,0)),(18,(0,0,1,0,0,1)),(12,(0,0,1,0,1,0)),(2,(0,0,1,0,1,1)),(2,(0,0,1,1,-1,-1)),(74,(0,0,1,1,0,-1))]
def typedRow186 : LPoly := [(58,(0,0,1,1,0,0)),(-4,(0,0,1,1,1,0)),(32,(0,1,0,-1,0,0)),(16,(0,1,0,-1,0,1)),(-8,(0,1,0,-1,1,1)),(8,(0,1,0,0,0,-1)),(232,(0,1,0,0,0,0)),(8,(0,1,0,0,0,1)),(-18,(0,1,0,0,1,0)),(-14,(0,1,0,0,1,1)),(16,(0,1,0,1,0,-1)),(32,(0,1,0,1,0,0)),(18,(0,1,0,1,1,0)),(14,(0,1,1,-1,0,0)),(10,(0,1,1,-1,0,1)),(-2,(0,1,1,-1,1,1)),(2,(0,1,1,0,0,-1)),(166,(0,1,1,0,0,0)),(2,(0,1,1,0,0,1)),(-12,(0,1,1,0,1,0))]
def typedRow187 : LPoly := [(-2,(0,1,1,0,1,1)),(10,(0,1,1,1,0,-1)),(14,(0,1,1,1,0,0)),(6,(0,1,1,1,1,0)),(6,(1,-1,-1,-1,-1,0)),(-2,(1,-1,-1,0,-1,-1)),(40,(1,-1,-1,0,-1,0)),(8,(1,-1,-1,1,-1,-1)),(18,(1,-1,0,-1,-1,0)),(-8,(1,-1,0,0,-1,-1)),(70,(1,-1,0,0,-1,0)),(26,(1,-1,0,1,-1,-1)),(14,(1,0,-1,-1,-1,0)),(4,(1,0,-1,-1,0,1)),(-6,(1,0,-1,0,-1,-1)),(70,(1,0,-1,0,-1,0)),(38,(1,0,-1,0,0,0)),(2,(1,0,-1,0,0,1)),(20,(1,0,-1,1,-1,-1)),(4,(1,0,-1,1,0,-1))]
def typedRow188 : LPoly := [(12,(1,0,-1,1,0,0)),(88,(1,0,0,-1,-1,0)),(60,(1,0,0,-1,0,1)),(-42,(1,0,0,0,-1,-1)),(346,(1,0,0,0,-1,0)),(348,(1,0,0,0,0,0)),(48,(1,0,0,0,0,1)),(156,(1,0,0,1,-1,-1)),(60,(1,0,0,1,0,-1)),(130,(1,0,0,1,0,0)),(14,(1,0,1,-1,-1,0)),(4,(1,0,1,-1,0,1)),(-6,(1,0,1,0,-1,-1)),(70,(1,0,1,0,-1,0)),(38,(1,0,1,0,0,0)),(2,(1,0,1,0,0,1)),(20,(1,0,1,1,-1,-1)),(4,(1,0,1,1,0,-1)),(12,(1,0,1,1,0,0)),(8,(1,1,0,-1,0,1))]
def typedRow189 : LPoly := [(76,(1,1,0,0,0,0)),(6,(1,1,0,0,0,1)),(8,(1,1,0,1,0,-1)),(26,(1,1,0,1,0,0)),(2,(1,1,1,-1,0,1)),(46,(1,1,1,0,0,0)),(2,(1,1,1,1,0,-1)),(8,(1,1,1,1,0,0))]
def SixPartition16R10PVal : LPoly := ((typedRow185++typedRow186)++(typedRow187++(typedRow188++typedRow189)))

def typedRow190 : LPoly := [(84,(1,0,0,0,-1,0)),(84,(0,0,0,0,0,-1)),(-42,(1,0,0,0,-1,-1)),(12,(0,0,0,0,0,1)),(12,(-1,0,-1,0,1,0)),(-6,(-1,0,-1,0,1,1)),(12,(0,0,0,0,0,-1)),(12,(1,0,-1,0,-1,0)),(-6,(1,0,-1,0,-1,-1)),(16,(1,0,0,1,-1,-1)),(16,(0,-1,0,-1,0,0)),(-8,(1,-1,0,0,-1,-1)),(4,(1,0,0,1,-1,-1)),(4,(0,-1,-1,-1,0,0)),(-2,(1,-1,-1,0,-1,-1)),(8,(1,0,1,0,-1,0)),(8,(-1,0,0,-1,0,0)),(-4,(0,0,1,-1,-1,0)),(40,(1,0,0,0,-1,0)),(40,(-1,0,0,-1,0,0))]
def typedRow191 : LPoly := [(-20,(0,0,0,-1,-1,0)),(8,(1,0,-1,0,-1,0)),(8,(-1,0,0,-1,0,0)),(-4,(0,0,-1,-1,-1,0)),(36,(1,0,0,0,-1,0)),(36,(-1,-1,0,0,0,0)),(-18,(0,-1,0,0,-1,0)),(16,(1,0,0,1,-1,-1)),(16,(-1,-1,0,0,0,0))]
def SixPartition16R10QLLRaw : LPoly := (typedRow190++typedRow191)
def SixPartition16R10QLLVal : LPoly := [(108,(0,0,0,0,0,1)),(-20,(0,0,0,1,1,0)),(-4,(0,0,1,-1,-1,0)),(-4,(0,0,1,1,1,0)),(-18,(0,1,0,0,1,0)),(16,(0,1,0,1,0,0)),(4,(0,1,1,1,0,0)),(-2,(1,-1,-1,0,-1,-1)),(-8,(1,-1,0,0,-1,-1)),(-6,(1,0,-1,0,-1,-1)),(20,(1,0,-1,0,-1,0)),(-42,(1,0,0,0,-1,-1)),(160,(1,0,0,0,-1,0)),(36,(1,0,0,1,-1,-1)),(56,(1,0,0,1,0,0)),(-6,(1,0,1,0,-1,-1)),(20,(1,0,1,0,-1,0)),(52,(1,1,0,0,0,0))]

def typedRow192 : LPoly := [(-8,(0,-1,0,1,-1,-1)),(24,(1,0,0,1,-1,-1)),(24,(-1,-1,0,-1,0,0)),(-12,(0,-1,0,0,-1,-1)),(4,(1,-1,0,0,-1,0)),(4,(-1,0,0,0,0,-1)),(-2,(0,-1,0,0,-1,-1)),(24,(0,-1,-1,0,0,0)),(24,(0,0,0,0,-1,0)),(-12,(0,-1,-1,0,-1,0)),(4,(1,0,0,1,-1,-1)),(4,(-1,-1,-1,0,0,0)),(-2,(0,-1,-1,1,-1,-1)),(4,(1,-1,-1,0,-1,0)),(4,(-1,0,0,0,0,-1)),(-2,(0,-1,-1,0,-1,-1)),(480,(0,0,0,1,0,-1)),(186,(1,0,0,0,-1,0)),(92,(1,0,0,1,-1,-1)),(384,(0,0,0,-1,0,0))]
def typedRow193 : LPoly := [(50,(0,0,0,0,0,-1)),(88,(1,0,0,-1,-1,0)),(14,(-1,0,-1,1,1,0)),(18,(0,0,-1,0,0,1)),(58,(0,0,-1,1,0,0)),(20,(-1,0,-1,-1,1,1)),(50,(-1,0,-1,0,1,0)),(74,(0,0,-1,-1,0,1)),(674,(0,0,-1,0,0,0)),(74,(0,0,-1,1,0,-1))]
def SixPartition16R10QLRRaw : LPoly := (typedRow192++typedRow193)
def typedRow194 : LPoly := [(50,(0,0,0,0,0,1)),(24,(0,0,0,0,1,0)),(480,(0,0,0,1,0,-1)),(384,(0,0,0,1,0,0)),(58,(0,0,1,-1,0,0)),(74,(0,0,1,-1,0,1)),(18,(0,0,1,0,0,-1)),(674,(0,0,1,0,0,0)),(74,(0,0,1,1,0,-1)),(-8,(0,1,0,-1,1,1)),(-14,(0,1,0,0,1,1)),(-2,(0,1,1,-1,1,1)),(24,(0,1,1,0,0,0)),(-12,(0,1,1,0,1,0)),(-2,(0,1,1,0,1,1)),(4,(1,-1,-1,0,-1,0)),(4,(1,-1,0,0,-1,0)),(88,(1,0,0,-1,-1,0)),(186,(1,0,0,0,-1,0)),(8,(1,0,0,0,0,1))]
def typedRow195 : LPoly := [(120,(1,0,0,1,-1,-1)),(14,(1,0,1,-1,-1,0)),(50,(1,0,1,0,-1,0)),(20,(1,0,1,1,-1,-1)),(24,(1,1,0,1,0,0)),(4,(1,1,1,0,0,0))]
def SixPartition16R10QLRVal : LPoly := (typedRow194++typedRow195)

def SixPartition16R10QLRaw : LPoly := SixPartition16R10QLLRaw++SixPartition16R10QLRRaw
def typedRow196 : LPoly := [(158,(0,0,0,0,0,1)),(24,(0,0,0,0,1,0)),(480,(0,0,0,1,0,-1)),(384,(0,0,0,1,0,0)),(-20,(0,0,0,1,1,0)),(-4,(0,0,1,-1,-1,0)),(58,(0,0,1,-1,0,0)),(74,(0,0,1,-1,0,1)),(18,(0,0,1,0,0,-1)),(674,(0,0,1,0,0,0)),(74,(0,0,1,1,0,-1)),(-4,(0,0,1,1,1,0)),(-8,(0,1,0,-1,1,1)),(-18,(0,1,0,0,1,0)),(-14,(0,1,0,0,1,1)),(16,(0,1,0,1,0,0)),(-2,(0,1,1,-1,1,1)),(24,(0,1,1,0,0,0)),(-12,(0,1,1,0,1,0)),(-2,(0,1,1,0,1,1))]
def typedRow197 : LPoly := [(4,(0,1,1,1,0,0)),(-2,(1,-1,-1,0,-1,-1)),(4,(1,-1,-1,0,-1,0)),(-8,(1,-1,0,0,-1,-1)),(4,(1,-1,0,0,-1,0)),(-6,(1,0,-1,0,-1,-1)),(20,(1,0,-1,0,-1,0)),(88,(1,0,0,-1,-1,0)),(-42,(1,0,0,0,-1,-1)),(346,(1,0,0,0,-1,0)),(8,(1,0,0,0,0,1)),(156,(1,0,0,1,-1,-1)),(56,(1,0,0,1,0,0)),(14,(1,0,1,-1,-1,0)),(-6,(1,0,1,0,-1,-1)),(70,(1,0,1,0,-1,0)),(20,(1,0,1,1,-1,-1)),(52,(1,1,0,0,0,0)),(24,(1,1,0,1,0,0)),(4,(1,1,1,0,0,0))]
def SixPartition16R10QLVal : LPoly := (typedRow196++typedRow197)

def typedRow198 : LPoly := [(50,(1,0,-1,0,-1,0)),(20,(1,0,-1,1,-1,-1)),(58,(0,0,-1,-1,0,0)),(18,(0,0,-1,0,0,-1)),(14,(1,0,-1,-1,-1,0)),(8,(0,-1,0,0,0,1)),(32,(0,-1,0,1,0,0)),(16,(0,-1,0,-1,0,1)),(232,(0,-1,0,0,0,0)),(16,(0,-1,0,1,0,-1)),(66,(1,-1,0,0,-1,0)),(26,(1,-1,0,1,-1,-1)),(16,(0,-1,0,-1,0,0)),(8,(0,-1,0,0,0,-1)),(18,(1,-1,0,-1,-1,0)),(2,(0,-1,-1,0,0,1)),(14,(0,-1,-1,1,0,0)),(10,(0,-1,-1,-1,0,1)),(142,(0,-1,-1,0,0,0)),(10,(0,-1,-1,1,0,-1))]
def typedRow199 : LPoly := [(36,(1,-1,-1,0,-1,0)),(8,(1,-1,-1,1,-1,-1)),(10,(0,-1,-1,-1,0,0)),(2,(0,-1,-1,0,0,-1)),(6,(1,-1,-1,-1,-1,0)),(4,(-1,0,1,-1,0,1)),(38,(-1,0,1,0,0,0)),(4,(-1,0,1,1,0,-1)),(12,(0,0,1,0,-1,0)),(2,(0,0,1,1,-1,-1))]
def SixPartition16R10QRLRaw : LPoly := (typedRow198++typedRow199)
def typedRow200 : LPoly := [(12,(0,0,1,0,-1,0)),(18,(0,0,1,0,0,1)),(2,(0,0,1,1,-1,-1)),(58,(0,0,1,1,0,0)),(32,(0,1,0,-1,0,0)),(16,(0,1,0,-1,0,1)),(8,(0,1,0,0,0,-1)),(232,(0,1,0,0,0,0)),(8,(0,1,0,0,0,1)),(16,(0,1,0,1,0,-1)),(16,(0,1,0,1,0,0)),(14,(0,1,1,-1,0,0)),(10,(0,1,1,-1,0,1)),(2,(0,1,1,0,0,-1)),(142,(0,1,1,0,0,0)),(2,(0,1,1,0,0,1)),(10,(0,1,1,1,0,-1)),(10,(0,1,1,1,0,0)),(6,(1,-1,-1,-1,-1,0)),(36,(1,-1,-1,0,-1,0))]
def typedRow201 : LPoly := [(8,(1,-1,-1,1,-1,-1)),(18,(1,-1,0,-1,-1,0)),(66,(1,-1,0,0,-1,0)),(26,(1,-1,0,1,-1,-1)),(14,(1,0,-1,-1,-1,0)),(4,(1,0,-1,-1,0,1)),(50,(1,0,-1,0,-1,0)),(38,(1,0,-1,0,0,0)),(20,(1,0,-1,1,-1,-1)),(4,(1,0,-1,1,0,-1))]
def SixPartition16R10QRLVal : LPoly := (typedRow200++typedRow201)

def typedRow202 : LPoly := [(12,(-1,0,1,-1,0,0)),(2,(-1,0,1,0,0,-1)),(2,(0,0,1,0,-1,-1)),(60,(-1,0,0,-1,0,1)),(348,(-1,0,0,0,0,0)),(60,(-1,0,0,1,0,-1)),(62,(0,0,0,0,-1,0)),(36,(0,0,0,1,-1,-1)),(74,(-1,0,0,-1,0,0)),(40,(-1,0,0,0,0,-1)),(36,(0,0,0,0,-1,-1)),(4,(-1,0,-1,-1,0,1)),(38,(-1,0,-1,0,0,0)),(4,(-1,0,-1,1,0,-1)),(12,(0,0,-1,0,-1,0)),(2,(0,0,-1,1,-1,-1)),(12,(-1,0,-1,-1,0,0)),(2,(-1,0,-1,0,0,-1)),(2,(0,0,-1,0,-1,-1)),(8,(-1,-1,0,-1,0,1))]
def typedRow203 : LPoly := [(24,(-1,-1,0,0,0,0)),(8,(-1,-1,0,1,0,-1)),(2,(-1,-1,0,-1,0,0)),(6,(-1,-1,0,0,0,-1)),(18,(0,-1,0,-1,-1,0)),(2,(-1,-1,-1,-1,0,1)),(42,(-1,-1,-1,0,0,0)),(2,(-1,-1,-1,1,0,-1)),(8,(-1,-1,-1,-1,0,0)),(6,(0,-1,-1,-1,-1,0))]
def SixPartition16R10QRRRaw : LPoly := (typedRow202++typedRow203)
def typedRow204 : LPoly := [(62,(0,0,0,0,1,0)),(36,(0,0,0,0,1,1)),(36,(0,0,0,1,-1,-1)),(2,(0,0,1,-1,1,1)),(2,(0,0,1,0,-1,-1)),(12,(0,0,1,0,1,0)),(2,(0,0,1,0,1,1)),(18,(0,1,0,1,1,0)),(6,(0,1,1,1,1,0)),(2,(1,0,-1,0,0,1)),(12,(1,0,-1,1,0,0)),(60,(1,0,0,-1,0,1)),(348,(1,0,0,0,0,0)),(40,(1,0,0,0,0,1)),(60,(1,0,0,1,0,-1)),(74,(1,0,0,1,0,0)),(4,(1,0,1,-1,0,1)),(38,(1,0,1,0,0,0)),(2,(1,0,1,0,0,1)),(4,(1,0,1,1,0,-1))]
def typedRow205 : LPoly := [(12,(1,0,1,1,0,0)),(8,(1,1,0,-1,0,1)),(24,(1,1,0,0,0,0)),(6,(1,1,0,0,0,1)),(8,(1,1,0,1,0,-1)),(2,(1,1,0,1,0,0)),(2,(1,1,1,-1,0,1)),(42,(1,1,1,0,0,0)),(2,(1,1,1,1,0,-1)),(8,(1,1,1,1,0,0))]
def SixPartition16R10QRRVal : LPoly := (typedRow204++typedRow205)

def SixPartition16R10QRRaw : LPoly := SixPartition16R10QRLRaw++SixPartition16R10QRRRaw
def typedRow206 : LPoly := [(62,(0,0,0,0,1,0)),(36,(0,0,0,0,1,1)),(36,(0,0,0,1,-1,-1)),(2,(0,0,1,-1,1,1)),(2,(0,0,1,0,-1,-1)),(12,(0,0,1,0,-1,0)),(18,(0,0,1,0,0,1)),(12,(0,0,1,0,1,0)),(2,(0,0,1,0,1,1)),(2,(0,0,1,1,-1,-1)),(58,(0,0,1,1,0,0)),(32,(0,1,0,-1,0,0)),(16,(0,1,0,-1,0,1)),(8,(0,1,0,0,0,-1)),(232,(0,1,0,0,0,0)),(8,(0,1,0,0,0,1)),(16,(0,1,0,1,0,-1)),(16,(0,1,0,1,0,0)),(18,(0,1,0,1,1,0)),(14,(0,1,1,-1,0,0))]
def typedRow207 : LPoly := [(10,(0,1,1,-1,0,1)),(2,(0,1,1,0,0,-1)),(142,(0,1,1,0,0,0)),(2,(0,1,1,0,0,1)),(10,(0,1,1,1,0,-1)),(10,(0,1,1,1,0,0)),(6,(0,1,1,1,1,0)),(6,(1,-1,-1,-1,-1,0)),(36,(1,-1,-1,0,-1,0)),(8,(1,-1,-1,1,-1,-1)),(18,(1,-1,0,-1,-1,0)),(66,(1,-1,0,0,-1,0)),(26,(1,-1,0,1,-1,-1)),(14,(1,0,-1,-1,-1,0)),(4,(1,0,-1,-1,0,1)),(50,(1,0,-1,0,-1,0)),(38,(1,0,-1,0,0,0)),(2,(1,0,-1,0,0,1)),(20,(1,0,-1,1,-1,-1)),(4,(1,0,-1,1,0,-1))]
def typedRow208 : LPoly := [(12,(1,0,-1,1,0,0)),(60,(1,0,0,-1,0,1)),(348,(1,0,0,0,0,0)),(40,(1,0,0,0,0,1)),(60,(1,0,0,1,0,-1)),(74,(1,0,0,1,0,0)),(4,(1,0,1,-1,0,1)),(38,(1,0,1,0,0,0)),(2,(1,0,1,0,0,1)),(4,(1,0,1,1,0,-1)),(12,(1,0,1,1,0,0)),(8,(1,1,0,-1,0,1)),(24,(1,1,0,0,0,0)),(6,(1,1,0,0,0,1)),(8,(1,1,0,1,0,-1)),(2,(1,1,0,1,0,0)),(2,(1,1,1,-1,0,1)),(42,(1,1,1,0,0,0)),(2,(1,1,1,1,0,-1)),(8,(1,1,1,1,0,0))]
def SixPartition16R10QRVal : LPoly := (typedRow206++(typedRow207++typedRow208))

def SixPartition16R10QRaw : LPoly := SixPartition16R10QLRaw++SixPartition16R10QRRaw
def typedRow209 : LPoly := [(158,(0,0,0,0,0,1)),(86,(0,0,0,0,1,0)),(36,(0,0,0,0,1,1)),(36,(0,0,0,1,-1,-1)),(480,(0,0,0,1,0,-1)),(384,(0,0,0,1,0,0)),(-20,(0,0,0,1,1,0)),(-4,(0,0,1,-1,-1,0)),(58,(0,0,1,-1,0,0)),(74,(0,0,1,-1,0,1)),(2,(0,0,1,-1,1,1)),(2,(0,0,1,0,-1,-1)),(12,(0,0,1,0,-1,0)),(18,(0,0,1,0,0,-1)),(674,(0,0,1,0,0,0)),(18,(0,0,1,0,0,1)),(12,(0,0,1,0,1,0)),(2,(0,0,1,0,1,1)),(2,(0,0,1,1,-1,-1)),(74,(0,0,1,1,0,-1))]
def typedRow210 : LPoly := [(58,(0,0,1,1,0,0)),(-4,(0,0,1,1,1,0)),(32,(0,1,0,-1,0,0)),(16,(0,1,0,-1,0,1)),(-8,(0,1,0,-1,1,1)),(8,(0,1,0,0,0,-1)),(232,(0,1,0,0,0,0)),(8,(0,1,0,0,0,1)),(-18,(0,1,0,0,1,0)),(-14,(0,1,0,0,1,1)),(16,(0,1,0,1,0,-1)),(32,(0,1,0,1,0,0)),(18,(0,1,0,1,1,0)),(14,(0,1,1,-1,0,0)),(10,(0,1,1,-1,0,1)),(-2,(0,1,1,-1,1,1)),(2,(0,1,1,0,0,-1)),(166,(0,1,1,0,0,0)),(2,(0,1,1,0,0,1)),(-12,(0,1,1,0,1,0))]
def typedRow211 : LPoly := [(-2,(0,1,1,0,1,1)),(10,(0,1,1,1,0,-1)),(14,(0,1,1,1,0,0)),(6,(0,1,1,1,1,0)),(6,(1,-1,-1,-1,-1,0)),(-2,(1,-1,-1,0,-1,-1)),(40,(1,-1,-1,0,-1,0)),(8,(1,-1,-1,1,-1,-1)),(18,(1,-1,0,-1,-1,0)),(-8,(1,-1,0,0,-1,-1)),(70,(1,-1,0,0,-1,0)),(26,(1,-1,0,1,-1,-1)),(14,(1,0,-1,-1,-1,0)),(4,(1,0,-1,-1,0,1)),(-6,(1,0,-1,0,-1,-1)),(70,(1,0,-1,0,-1,0)),(38,(1,0,-1,0,0,0)),(2,(1,0,-1,0,0,1)),(20,(1,0,-1,1,-1,-1)),(4,(1,0,-1,1,0,-1))]
def typedRow212 : LPoly := [(12,(1,0,-1,1,0,0)),(88,(1,0,0,-1,-1,0)),(60,(1,0,0,-1,0,1)),(-42,(1,0,0,0,-1,-1)),(346,(1,0,0,0,-1,0)),(348,(1,0,0,0,0,0)),(48,(1,0,0,0,0,1)),(156,(1,0,0,1,-1,-1)),(60,(1,0,0,1,0,-1)),(130,(1,0,0,1,0,0)),(14,(1,0,1,-1,-1,0)),(4,(1,0,1,-1,0,1)),(-6,(1,0,1,0,-1,-1)),(70,(1,0,1,0,-1,0)),(38,(1,0,1,0,0,0)),(2,(1,0,1,0,0,1)),(20,(1,0,1,1,-1,-1)),(4,(1,0,1,1,0,-1)),(12,(1,0,1,1,0,0)),(8,(1,1,0,-1,0,1))]
def typedRow213 : LPoly := [(76,(1,1,0,0,0,0)),(6,(1,1,0,0,0,1)),(8,(1,1,0,1,0,-1)),(26,(1,1,0,1,0,0)),(2,(1,1,1,-1,0,1)),(46,(1,1,1,0,0,0)),(2,(1,1,1,1,0,-1)),(8,(1,1,1,1,0,0))]
def SixPartition16R10QVal : LPoly := ((typedRow209++typedRow210)++(typedRow211++(typedRow212++typedRow213)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R10PLLLEq : normGapFuel 174 SixPartition16R10PLLLRaw = SixPartition16R10PLLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R10PLLREq : normGapFuel 174 SixPartition16R10PLLRRaw = SixPartition16R10PLLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R10PLLEq : normGapFuel 175 SixPartition16R10PLLRaw = SixPartition16R10PLLVal := by
  change addLP (normGapFuel 174 SixPartition16R10PLLLRaw) (normGapFuel 174 SixPartition16R10PLLRRaw) = SixPartition16R10PLLVal
  rw [SixPartition16R10PLLLEq,SixPartition16R10PLLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R10PLRLEq : normGapFuel 174 SixPartition16R10PLRLRaw = SixPartition16R10PLRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R10PLRREq : normGapFuel 174 SixPartition16R10PLRRRaw = SixPartition16R10PLRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R10PLREq : normGapFuel 175 SixPartition16R10PLRRaw = SixPartition16R10PLRVal := by
  change addLP (normGapFuel 174 SixPartition16R10PLRLRaw) (normGapFuel 174 SixPartition16R10PLRRRaw) = SixPartition16R10PLRVal
  rw [SixPartition16R10PLRLEq,SixPartition16R10PLRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R10PLEq : normGapFuel 176 SixPartition16R10PLRaw = SixPartition16R10PLVal := by
  change addLP (normGapFuel 175 SixPartition16R10PLLRaw) (normGapFuel 175 SixPartition16R10PLRRaw) = SixPartition16R10PLVal
  rw [SixPartition16R10PLLEq,SixPartition16R10PLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R10PRLLEq : normGapFuel 174 SixPartition16R10PRLLRaw = SixPartition16R10PRLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R10PRLREq : normGapFuel 174 SixPartition16R10PRLRRaw = SixPartition16R10PRLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R10PRLEq : normGapFuel 175 SixPartition16R10PRLRaw = SixPartition16R10PRLVal := by
  change addLP (normGapFuel 174 SixPartition16R10PRLLRaw) (normGapFuel 174 SixPartition16R10PRLRRaw) = SixPartition16R10PRLVal
  rw [SixPartition16R10PRLLEq,SixPartition16R10PRLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R10PRRLEq : normGapFuel 174 SixPartition16R10PRRLRaw = SixPartition16R10PRRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R10PRRREq : normGapFuel 174 SixPartition16R10PRRRRaw = SixPartition16R10PRRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R10PRREq : normGapFuel 175 SixPartition16R10PRRRaw = SixPartition16R10PRRVal := by
  change addLP (normGapFuel 174 SixPartition16R10PRRLRaw) (normGapFuel 174 SixPartition16R10PRRRRaw) = SixPartition16R10PRRVal
  rw [SixPartition16R10PRRLEq,SixPartition16R10PRRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R10PREq : normGapFuel 176 SixPartition16R10PRRaw = SixPartition16R10PRVal := by
  change addLP (normGapFuel 175 SixPartition16R10PRLRaw) (normGapFuel 175 SixPartition16R10PRRRaw) = SixPartition16R10PRVal
  rw [SixPartition16R10PRLEq,SixPartition16R10PRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R10PEq : normGapFuel 177 SixPartition16R10PRaw = SixPartition16R10PVal := by
  change addLP (normGapFuel 176 SixPartition16R10PLRaw) (normGapFuel 176 SixPartition16R10PRRaw) = SixPartition16R10PVal
  rw [SixPartition16R10PLEq,SixPartition16R10PREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R10QLLEq : normGapFuel 117 SixPartition16R10QLLRaw = SixPartition16R10QLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R10QLREq : normGapFuel 117 SixPartition16R10QLRRaw = SixPartition16R10QLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R10QLEq : normGapFuel 118 SixPartition16R10QLRaw = SixPartition16R10QLVal := by
  change addLP (normGapFuel 117 SixPartition16R10QLLRaw) (normGapFuel 117 SixPartition16R10QLRRaw) = SixPartition16R10QLVal
  rw [SixPartition16R10QLLEq,SixPartition16R10QLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R10QRLEq : normGapFuel 117 SixPartition16R10QRLRaw = SixPartition16R10QRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R10QRREq : normGapFuel 117 SixPartition16R10QRRRaw = SixPartition16R10QRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R10QREq : normGapFuel 118 SixPartition16R10QRRaw = SixPartition16R10QRVal := by
  change addLP (normGapFuel 117 SixPartition16R10QRLRaw) (normGapFuel 117 SixPartition16R10QRRRaw) = SixPartition16R10QRVal
  rw [SixPartition16R10QRLEq,SixPartition16R10QRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R10QEq : normGapFuel 119 SixPartition16R10QRaw = SixPartition16R10QVal := by
  change addLP (normGapFuel 118 SixPartition16R10QLRaw) (normGapFuel 118 SixPartition16R10QRRaw) = SixPartition16R10QVal
  rw [SixPartition16R10QLEq,SixPartition16R10QREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap16CompRow10 : normGapLP SixGap16Row10=normGapLP (compLP SixGap16CertRow10.1 SixGap16CertRow10.2) := by
  change normGapFuel 177 SixPartition16R10PRaw=normGapFuel 119 SixPartition16R10QRaw
  rw [SixPartition16R10PEq,SixPartition16R10QEq]
  rfl

def typedRow214 : LPoly := [(3,(-1,-1,-1,-1,0,0)),(1,(-1,-1,-1,-1,0,1)),(1,(-1,-1,-1,0,0,-1)),(5,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,1,0,-1)),(3,(-1,-1,0,-1,0,0)),(1,(-1,-1,0,-1,0,1)),(1,(-1,-1,0,0,0,-1)),(5,(-1,-1,0,0,0,0)),(1,(-1,-1,0,1,0,-1)),(1,(-1,0,-1,-1,0,0)),(1,(-1,0,-1,-1,0,1)),(4,(-1,0,-1,-1,1,1)),(1,(-1,0,-1,0,0,-1)),(2,(-1,0,-1,0,0,0)),(6,(-1,0,-1,0,1,0)),(-1,(-1,0,-1,0,1,1)),(1,(-1,0,-1,1,0,-1)),(2,(-1,0,-1,1,1,0)),(8,(-1,0,0,-1,0,0))]
def typedRow215 : LPoly := [(6,(-1,0,0,-1,0,1)),(11,(-1,0,0,-1,1,1)),(6,(-1,0,0,0,0,-1)),(15,(-1,0,0,0,0,0)),(15,(-1,0,0,0,1,0)),(-2,(-1,0,0,0,1,1)),(6,(-1,0,0,1,0,-1)),(4,(-1,0,0,1,1,0)),(1,(-1,0,1,-1,0,0)),(1,(-1,0,1,-1,0,1)),(4,(-1,0,1,-1,1,1)),(1,(-1,0,1,0,0,-1)),(2,(-1,0,1,0,0,0)),(6,(-1,0,1,0,1,0)),(-1,(-1,0,1,0,1,1)),(1,(-1,0,1,1,0,-1)),(2,(-1,0,1,1,1,0)),(3,(-1,1,0,-1,1,1)),(5,(-1,1,0,0,1,0)),(-1,(-1,1,0,0,1,1))]
def typedRow216 : LPoly := [(2,(-1,1,0,1,1,0)),(3,(-1,1,1,-1,1,1)),(5,(-1,1,1,0,1,0)),(-1,(-1,1,1,0,1,1)),(2,(-1,1,1,1,1,0)),(2,(0,-1,-1,-1,-1,0)),(3,(0,-1,-1,-1,0,0)),(1,(0,-1,-1,-1,0,1)),(-2,(0,-1,-1,0,-1,-1)),(-1,(0,-1,-1,0,-1,0)),(1,(0,-1,-1,0,0,-1)),(11,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1)),(-1,(0,-1,-1,1,-1,-1)),(1,(0,-1,-1,1,0,-1)),(3,(0,-1,-1,1,0,0)),(2,(0,-1,0,-1,-1,0)),(3,(0,-1,0,-1,0,0)),(1,(0,-1,0,-1,0,1)),(-2,(0,-1,0,0,-1,-1))]
def typedRow217 : LPoly := [(-1,(0,-1,0,0,-1,0)),(1,(0,-1,0,0,0,-1)),(11,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(-1,(0,-1,0,1,-1,-1)),(1,(0,-1,0,1,0,-1)),(3,(0,-1,0,1,0,0)),(5,(0,0,-1,-1,0,0)),(7,(0,0,-1,-1,0,1)),(1,(0,0,-1,-1,1,1)),(1,(0,0,-1,0,-1,-1)),(1,(0,0,-1,0,-1,0)),(3,(0,0,-1,0,0,-1)),(29,(0,0,-1,0,0,0)),(3,(0,0,-1,0,0,1)),(1,(0,0,-1,0,1,0)),(1,(0,0,-1,0,1,1)),(1,(0,0,-1,1,-1,-1)),(7,(0,0,-1,1,0,-1)),(5,(0,0,-1,1,0,0))]
def typedRow218 : LPoly := [(16,(0,0,0,-1,0,0)),(22,(0,0,0,-1,0,1)),(5,(0,0,0,-1,1,1)),(5,(0,0,0,0,-1,-1)),(5,(0,0,0,0,-1,0)),(10,(0,0,0,0,0,-1)),(93,(0,0,0,0,0,0)),(10,(0,0,0,0,0,1)),(5,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(5,(0,0,0,1,-1,-1)),(22,(0,0,0,1,0,-1)),(16,(0,0,0,1,0,0)),(5,(0,0,1,-1,0,0)),(7,(0,0,1,-1,0,1)),(1,(0,0,1,-1,1,1)),(1,(0,0,1,0,-1,-1)),(1,(0,0,1,0,-1,0)),(3,(0,0,1,0,0,-1)),(29,(0,0,1,0,0,0))]
def typedRow219 : LPoly := [(3,(0,0,1,0,0,1)),(1,(0,0,1,0,1,0)),(1,(0,0,1,0,1,1)),(1,(0,0,1,1,-1,-1)),(7,(0,0,1,1,0,-1)),(5,(0,0,1,1,0,0)),(3,(0,1,0,-1,0,0)),(1,(0,1,0,-1,0,1)),(-1,(0,1,0,-1,1,1)),(1,(0,1,0,0,0,-1)),(11,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(-1,(0,1,0,0,1,0)),(-2,(0,1,0,0,1,1)),(1,(0,1,0,1,0,-1)),(3,(0,1,0,1,0,0)),(2,(0,1,0,1,1,0)),(3,(0,1,1,-1,0,0)),(1,(0,1,1,-1,0,1)),(-1,(0,1,1,-1,1,1))]
def typedRow220 : LPoly := [(1,(0,1,1,0,0,-1)),(11,(0,1,1,0,0,0)),(1,(0,1,1,0,0,1)),(-1,(0,1,1,0,1,0)),(-2,(0,1,1,0,1,1)),(1,(0,1,1,1,0,-1)),(3,(0,1,1,1,0,0)),(2,(0,1,1,1,1,0)),(2,(1,-1,-1,-1,-1,0)),(-1,(1,-1,-1,0,-1,-1)),(5,(1,-1,-1,0,-1,0)),(3,(1,-1,-1,1,-1,-1)),(2,(1,-1,0,-1,-1,0)),(-1,(1,-1,0,0,-1,-1)),(5,(1,-1,0,0,-1,0)),(3,(1,-1,0,1,-1,-1)),(2,(1,0,-1,-1,-1,0)),(1,(1,0,-1,-1,0,1)),(-1,(1,0,-1,0,-1,-1)),(6,(1,0,-1,0,-1,0))]
def typedRow221 : LPoly := [(2,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(4,(1,0,-1,1,-1,-1)),(1,(1,0,-1,1,0,-1)),(1,(1,0,-1,1,0,0)),(4,(1,0,0,-1,-1,0)),(6,(1,0,0,-1,0,1)),(-2,(1,0,0,0,-1,-1)),(15,(1,0,0,0,-1,0)),(15,(1,0,0,0,0,0)),(6,(1,0,0,0,0,1)),(11,(1,0,0,1,-1,-1)),(6,(1,0,0,1,0,-1)),(8,(1,0,0,1,0,0)),(2,(1,0,1,-1,-1,0)),(1,(1,0,1,-1,0,1)),(-1,(1,0,1,0,-1,-1)),(6,(1,0,1,0,-1,0)),(2,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1))]
def typedRow222 : LPoly := [(4,(1,0,1,1,-1,-1)),(1,(1,0,1,1,0,-1)),(1,(1,0,1,1,0,0)),(1,(1,1,0,-1,0,1)),(5,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(1,(1,1,0,1,0,-1)),(3,(1,1,0,1,0,0)),(1,(1,1,1,-1,0,1)),(5,(1,1,1,0,0,0)),(1,(1,1,1,0,0,1)),(1,(1,1,1,1,0,-1)),(3,(1,1,1,1,0,0))]
def SixGap16Row11 : LPoly := (((typedRow214++typedRow215)++(typedRow216++typedRow217))++((typedRow218++typedRow219)++(typedRow220++(typedRow221++typedRow222))))
def typedRow223 : Residual := [(32,(0,0,0,1,0,-1)),(30,(1,0,0,0,-1,0)),(18,(1,0,0,1,-1,-1)),(32,(0,0,0,-1,0,0)),(8,(0,0,0,0,0,-1)),(4,(-1,0,-1,1,1,0)),(6,(0,0,-1,0,0,1)),(10,(0,0,-1,1,0,0)),(8,(-1,0,-1,-1,1,1)),(8,(-1,0,-1,0,1,0)),(14,(0,0,-1,-1,0,1)),(58,(0,0,-1,0,0,0)),(14,(0,0,-1,1,0,-1)),(8,(1,0,-1,0,-1,0)),(8,(1,0,-1,1,-1,-1)),(10,(0,0,-1,-1,0,0)),(6,(0,0,-1,0,0,-1)),(4,(1,0,-1,-1,-1,0)),(2,(0,-1,0,0,0,1)),(6,(0,-1,0,1,0,0))]
def typedRow224 : Residual := [(2,(0,-1,0,-1,0,1)),(14,(0,-1,0,0,0,0)),(2,(0,-1,0,1,0,-1)),(2,(1,-1,0,0,-1,0)),(6,(1,-1,0,1,-1,-1)),(6,(0,-1,0,-1,0,0)),(2,(0,-1,0,0,0,-1)),(2,(0,-1,-1,0,0,1)),(6,(0,-1,-1,1,0,0)),(2,(0,-1,-1,-1,0,1)),(10,(0,-1,-1,0,0,0)),(2,(0,-1,-1,1,0,-1)),(6,(1,-1,-1,0,-1,0)),(6,(1,-1,-1,1,-1,-1)),(6,(0,-1,-1,-1,0,0)),(2,(0,-1,-1,0,0,-1)),(4,(1,-1,-1,-1,-1,0)),(2,(-1,0,1,-1,0,1)),(4,(-1,0,1,0,0,0)),(2,(-1,0,1,1,0,-1))]
def typedRow225 : Residual := [(2,(0,0,1,0,-1,0)),(2,(0,0,1,1,-1,-1)),(2,(-1,0,1,-1,0,0)),(2,(-1,0,1,0,0,-1)),(2,(0,0,1,0,-1,-1)),(12,(-1,0,0,-1,0,1)),(30,(-1,0,0,0,0,0)),(12,(-1,0,0,1,0,-1)),(2,(0,0,0,0,-1,0)),(6,(0,0,0,1,-1,-1)),(16,(-1,0,0,-1,0,0)),(4,(-1,0,0,0,0,-1)),(2,(0,0,0,0,-1,-1)),(2,(-1,0,-1,-1,0,1)),(4,(-1,0,-1,0,0,0)),(2,(-1,0,-1,1,0,-1)),(2,(0,0,-1,0,-1,0)),(2,(0,0,-1,1,-1,-1)),(2,(-1,0,-1,-1,0,0)),(2,(-1,0,-1,0,0,-1))]
def typedRow226 : Residual := [(2,(0,0,-1,0,-1,-1)),(2,(-1,-1,0,-1,0,1)),(10,(-1,-1,0,0,0,0)),(2,(-1,-1,0,1,0,-1)),(6,(-1,-1,0,-1,0,0)),(2,(-1,-1,0,0,0,-1)),(4,(0,-1,0,-1,-1,0)),(2,(-1,-1,-1,-1,0,1)),(6,(-1,-1,-1,0,0,0)),(2,(-1,-1,-1,1,0,-1)),(6,(-1,-1,-1,-1,0,0)),(2,(-1,-1,-1,0,0,-1)),(4,(0,-1,-1,-1,-1,0))]
def SixGap16CertRow11 : CertRow := ([(4,(0,0,0,1,0,-1),(1,0,0,-1,-1,0)),(2,(0,0,0,0,0,1),(-1,0,-1,0,1,0)),(2,(0,0,0,0,0,-1),(1,0,-1,0,-1,0)),(2,(0,0,0,1,0,-1),(1,-1,0,-1,-1,0)),(2,(0,0,0,0,0,-1),(1,-1,-1,0,-1,0)),(2,(0,-1,0,0,0,0),(0,0,0,0,-1,0)),(2,(0,-1,0,0,0,0),(0,0,0,1,-1,-1)),(4,(1,-1,0,0,-1,0),(-1,0,0,0,0,-1)),(2,(0,-1,-1,0,0,0),(0,0,0,0,-1,0)),(2,(1,0,0,1,-1,-1),(-1,-1,-1,0,0,0)),(4,(0,-1,-1,0,0,0),(0,0,0,0,-1,-1))],((typedRow223++typedRow224)++(typedRow225++typedRow226)))
def typedRow227 : LPoly := [(3,(-1,-1,-1,-1,0,0)),(1,(-1,-1,-1,-1,0,1)),(1,(-1,-1,-1,0,0,-1)),(5,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,1,0,-1)),(3,(-1,-1,0,-1,0,0)),(1,(-1,-1,0,-1,0,1)),(1,(-1,-1,0,0,0,-1)),(5,(-1,-1,0,0,0,0)),(1,(-1,-1,0,1,0,-1)),(1,(-1,0,-1,-1,0,0)),(1,(-1,0,-1,-1,0,1)),(4,(-1,0,-1,-1,1,1)),(1,(-1,0,-1,0,0,-1)),(2,(-1,0,-1,0,0,0)),(6,(-1,0,-1,0,1,0)),(-1,(-1,0,-1,0,1,1)),(1,(-1,0,-1,1,0,-1)),(2,(-1,0,-1,1,1,0)),(8,(-1,0,0,-1,0,0))]
def typedRow228 : LPoly := [(6,(-1,0,0,-1,0,1))]
def SixPartition16R11PLLLRaw : LPoly := (typedRow227++typedRow228)
def typedRow229 : LPoly := [(6,(1,0,0,1,0,-1)),(8,(1,0,0,1,0,0)),(2,(1,0,1,-1,-1,0)),(1,(1,0,1,-1,0,1)),(-1,(1,0,1,0,-1,-1)),(6,(1,0,1,0,-1,0)),(2,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(4,(1,0,1,1,-1,-1)),(1,(1,0,1,1,0,-1)),(1,(1,0,1,1,0,0)),(1,(1,1,0,-1,0,1)),(5,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(1,(1,1,0,1,0,-1)),(3,(1,1,0,1,0,0)),(1,(1,1,1,-1,0,1)),(5,(1,1,1,0,0,0)),(1,(1,1,1,0,0,1)),(1,(1,1,1,1,0,-1))]
def typedRow230 : LPoly := [(3,(1,1,1,1,0,0))]
def SixPartition16R11PLLLVal : LPoly := (typedRow229++typedRow230)

def typedRow231 : LPoly := [(11,(-1,0,0,-1,1,1)),(6,(-1,0,0,0,0,-1)),(15,(-1,0,0,0,0,0)),(15,(-1,0,0,0,1,0)),(-2,(-1,0,0,0,1,1)),(6,(-1,0,0,1,0,-1)),(4,(-1,0,0,1,1,0)),(1,(-1,0,1,-1,0,0)),(1,(-1,0,1,-1,0,1)),(4,(-1,0,1,-1,1,1)),(1,(-1,0,1,0,0,-1)),(2,(-1,0,1,0,0,0)),(6,(-1,0,1,0,1,0)),(-1,(-1,0,1,0,1,1)),(1,(-1,0,1,1,0,-1)),(2,(-1,0,1,1,1,0)),(3,(-1,1,0,-1,1,1)),(5,(-1,1,0,0,1,0)),(-1,(-1,1,0,0,1,1)),(2,(-1,1,0,1,1,0))]
def typedRow232 : LPoly := [(3,(-1,1,1,-1,1,1)),(5,(-1,1,1,0,1,0))]
def SixPartition16R11PLLRRaw : LPoly := (typedRow231++typedRow232)
def typedRow233 : LPoly := [(5,(1,-1,-1,0,-1,0)),(3,(1,-1,-1,1,-1,-1)),(2,(1,-1,0,-1,-1,0)),(-1,(1,-1,0,0,-1,-1)),(5,(1,-1,0,0,-1,0)),(3,(1,-1,0,1,-1,-1)),(2,(1,0,-1,-1,-1,0)),(1,(1,0,-1,-1,0,1)),(-1,(1,0,-1,0,-1,-1)),(6,(1,0,-1,0,-1,0)),(2,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(4,(1,0,-1,1,-1,-1)),(1,(1,0,-1,1,0,-1)),(1,(1,0,-1,1,0,0)),(4,(1,0,0,-1,-1,0)),(6,(1,0,0,-1,0,1)),(-2,(1,0,0,0,-1,-1)),(15,(1,0,0,0,-1,0)),(15,(1,0,0,0,0,0))]
def typedRow234 : LPoly := [(6,(1,0,0,0,0,1)),(11,(1,0,0,1,-1,-1))]
def SixPartition16R11PLLRVal : LPoly := (typedRow233++typedRow234)

def SixPartition16R11PLLRaw : LPoly := SixPartition16R11PLLLRaw++SixPartition16R11PLLRRaw
def typedRow235 : LPoly := [(5,(1,-1,-1,0,-1,0)),(3,(1,-1,-1,1,-1,-1)),(2,(1,-1,0,-1,-1,0)),(-1,(1,-1,0,0,-1,-1)),(5,(1,-1,0,0,-1,0)),(3,(1,-1,0,1,-1,-1)),(2,(1,0,-1,-1,-1,0)),(1,(1,0,-1,-1,0,1)),(-1,(1,0,-1,0,-1,-1)),(6,(1,0,-1,0,-1,0)),(2,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(4,(1,0,-1,1,-1,-1)),(1,(1,0,-1,1,0,-1)),(1,(1,0,-1,1,0,0)),(4,(1,0,0,-1,-1,0)),(6,(1,0,0,-1,0,1)),(-2,(1,0,0,0,-1,-1)),(15,(1,0,0,0,-1,0)),(15,(1,0,0,0,0,0))]
def typedRow236 : LPoly := [(6,(1,0,0,0,0,1)),(11,(1,0,0,1,-1,-1)),(6,(1,0,0,1,0,-1)),(8,(1,0,0,1,0,0)),(2,(1,0,1,-1,-1,0)),(1,(1,0,1,-1,0,1)),(-1,(1,0,1,0,-1,-1)),(6,(1,0,1,0,-1,0)),(2,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(4,(1,0,1,1,-1,-1)),(1,(1,0,1,1,0,-1)),(1,(1,0,1,1,0,0)),(1,(1,1,0,-1,0,1)),(5,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(1,(1,1,0,1,0,-1)),(3,(1,1,0,1,0,0)),(1,(1,1,1,-1,0,1)),(5,(1,1,1,0,0,0))]
def typedRow237 : LPoly := [(1,(1,1,1,0,0,1)),(1,(1,1,1,1,0,-1)),(3,(1,1,1,1,0,0))]
def SixPartition16R11PLLVal : LPoly := (typedRow235++(typedRow236++typedRow237))

def typedRow238 : LPoly := [(-1,(-1,1,1,0,1,1)),(2,(-1,1,1,1,1,0)),(2,(0,-1,-1,-1,-1,0)),(3,(0,-1,-1,-1,0,0)),(1,(0,-1,-1,-1,0,1)),(-2,(0,-1,-1,0,-1,-1)),(-1,(0,-1,-1,0,-1,0)),(1,(0,-1,-1,0,0,-1)),(11,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1)),(-1,(0,-1,-1,1,-1,-1)),(1,(0,-1,-1,1,0,-1)),(3,(0,-1,-1,1,0,0)),(2,(0,-1,0,-1,-1,0)),(3,(0,-1,0,-1,0,0)),(1,(0,-1,0,-1,0,1)),(-2,(0,-1,0,0,-1,-1)),(-1,(0,-1,0,0,-1,0)),(1,(0,-1,0,0,0,-1)),(11,(0,-1,0,0,0,0))]
def typedRow239 : LPoly := [(1,(0,-1,0,0,0,1))]
def SixPartition16R11PLRLRaw : LPoly := (typedRow238++typedRow239)
def typedRow240 : LPoly := [(1,(0,1,0,0,0,-1)),(11,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(-1,(0,1,0,0,1,0)),(-2,(0,1,0,0,1,1)),(1,(0,1,0,1,0,-1)),(3,(0,1,0,1,0,0)),(2,(0,1,0,1,1,0)),(3,(0,1,1,-1,0,0)),(1,(0,1,1,-1,0,1)),(-1,(0,1,1,-1,1,1)),(1,(0,1,1,0,0,-1)),(11,(0,1,1,0,0,0)),(1,(0,1,1,0,0,1)),(-1,(0,1,1,0,1,0)),(-2,(0,1,1,0,1,1)),(1,(0,1,1,1,0,-1)),(3,(0,1,1,1,0,0)),(2,(0,1,1,1,1,0)),(2,(1,-1,-1,-1,-1,0))]
def typedRow241 : LPoly := [(-1,(1,-1,-1,0,-1,-1))]
def SixPartition16R11PLRLVal : LPoly := (typedRow240++typedRow241)

def typedRow242 : LPoly := [(-1,(0,-1,0,1,-1,-1)),(1,(0,-1,0,1,0,-1)),(3,(0,-1,0,1,0,0)),(5,(0,0,-1,-1,0,0)),(7,(0,0,-1,-1,0,1)),(1,(0,0,-1,-1,1,1)),(1,(0,0,-1,0,-1,-1)),(1,(0,0,-1,0,-1,0)),(3,(0,0,-1,0,0,-1)),(29,(0,0,-1,0,0,0)),(3,(0,0,-1,0,0,1)),(1,(0,0,-1,0,1,0)),(1,(0,0,-1,0,1,1)),(1,(0,0,-1,1,-1,-1)),(7,(0,0,-1,1,0,-1)),(5,(0,0,-1,1,0,0)),(16,(0,0,0,-1,0,0)),(22,(0,0,0,-1,0,1)),(5,(0,0,0,-1,1,1)),(5,(0,0,0,0,-1,-1))]
def typedRow243 : LPoly := [(5,(0,0,0,0,-1,0)),(10,(0,0,0,0,0,-1))]
def SixPartition16R11PLRRRaw : LPoly := (typedRow242++typedRow243)
def typedRow244 : LPoly := [(10,(0,0,0,0,0,1)),(5,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(5,(0,0,0,1,-1,-1)),(22,(0,0,0,1,0,-1)),(16,(0,0,0,1,0,0)),(5,(0,0,1,-1,0,0)),(7,(0,0,1,-1,0,1)),(1,(0,0,1,-1,1,1)),(1,(0,0,1,0,-1,-1)),(1,(0,0,1,0,-1,0)),(3,(0,0,1,0,0,-1)),(29,(0,0,1,0,0,0)),(3,(0,0,1,0,0,1)),(1,(0,0,1,0,1,0)),(1,(0,0,1,0,1,1)),(1,(0,0,1,1,-1,-1)),(7,(0,0,1,1,0,-1)),(5,(0,0,1,1,0,0)),(3,(0,1,0,-1,0,0))]
def typedRow245 : LPoly := [(1,(0,1,0,-1,0,1)),(-1,(0,1,0,-1,1,1))]
def SixPartition16R11PLRRVal : LPoly := (typedRow244++typedRow245)

def SixPartition16R11PLRRaw : LPoly := SixPartition16R11PLRLRaw++SixPartition16R11PLRRRaw
def typedRow246 : LPoly := [(10,(0,0,0,0,0,1)),(5,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(5,(0,0,0,1,-1,-1)),(22,(0,0,0,1,0,-1)),(16,(0,0,0,1,0,0)),(5,(0,0,1,-1,0,0)),(7,(0,0,1,-1,0,1)),(1,(0,0,1,-1,1,1)),(1,(0,0,1,0,-1,-1)),(1,(0,0,1,0,-1,0)),(3,(0,0,1,0,0,-1)),(29,(0,0,1,0,0,0)),(3,(0,0,1,0,0,1)),(1,(0,0,1,0,1,0)),(1,(0,0,1,0,1,1)),(1,(0,0,1,1,-1,-1)),(7,(0,0,1,1,0,-1)),(5,(0,0,1,1,0,0)),(3,(0,1,0,-1,0,0))]
def typedRow247 : LPoly := [(1,(0,1,0,-1,0,1)),(-1,(0,1,0,-1,1,1)),(1,(0,1,0,0,0,-1)),(11,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(-1,(0,1,0,0,1,0)),(-2,(0,1,0,0,1,1)),(1,(0,1,0,1,0,-1)),(3,(0,1,0,1,0,0)),(2,(0,1,0,1,1,0)),(3,(0,1,1,-1,0,0)),(1,(0,1,1,-1,0,1)),(-1,(0,1,1,-1,1,1)),(1,(0,1,1,0,0,-1)),(11,(0,1,1,0,0,0)),(1,(0,1,1,0,0,1)),(-1,(0,1,1,0,1,0)),(-2,(0,1,1,0,1,1)),(1,(0,1,1,1,0,-1)),(3,(0,1,1,1,0,0))]
def typedRow248 : LPoly := [(2,(0,1,1,1,1,0)),(2,(1,-1,-1,-1,-1,0)),(-1,(1,-1,-1,0,-1,-1))]
def SixPartition16R11PLRVal : LPoly := (typedRow246++(typedRow247++typedRow248))

def SixPartition16R11PLRaw : LPoly := SixPartition16R11PLLRaw++SixPartition16R11PLRRaw
def typedRow249 : LPoly := [(10,(0,0,0,0,0,1)),(5,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(5,(0,0,0,1,-1,-1)),(22,(0,0,0,1,0,-1)),(16,(0,0,0,1,0,0)),(5,(0,0,1,-1,0,0)),(7,(0,0,1,-1,0,1)),(1,(0,0,1,-1,1,1)),(1,(0,0,1,0,-1,-1)),(1,(0,0,1,0,-1,0)),(3,(0,0,1,0,0,-1)),(29,(0,0,1,0,0,0)),(3,(0,0,1,0,0,1)),(1,(0,0,1,0,1,0)),(1,(0,0,1,0,1,1)),(1,(0,0,1,1,-1,-1)),(7,(0,0,1,1,0,-1)),(5,(0,0,1,1,0,0)),(3,(0,1,0,-1,0,0))]
def typedRow250 : LPoly := [(1,(0,1,0,-1,0,1)),(-1,(0,1,0,-1,1,1)),(1,(0,1,0,0,0,-1)),(11,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(-1,(0,1,0,0,1,0)),(-2,(0,1,0,0,1,1)),(1,(0,1,0,1,0,-1)),(3,(0,1,0,1,0,0)),(2,(0,1,0,1,1,0)),(3,(0,1,1,-1,0,0)),(1,(0,1,1,-1,0,1)),(-1,(0,1,1,-1,1,1)),(1,(0,1,1,0,0,-1)),(11,(0,1,1,0,0,0)),(1,(0,1,1,0,0,1)),(-1,(0,1,1,0,1,0)),(-2,(0,1,1,0,1,1)),(1,(0,1,1,1,0,-1)),(3,(0,1,1,1,0,0))]
def typedRow251 : LPoly := [(2,(0,1,1,1,1,0)),(2,(1,-1,-1,-1,-1,0)),(-1,(1,-1,-1,0,-1,-1)),(5,(1,-1,-1,0,-1,0)),(3,(1,-1,-1,1,-1,-1)),(2,(1,-1,0,-1,-1,0)),(-1,(1,-1,0,0,-1,-1)),(5,(1,-1,0,0,-1,0)),(3,(1,-1,0,1,-1,-1)),(2,(1,0,-1,-1,-1,0)),(1,(1,0,-1,-1,0,1)),(-1,(1,0,-1,0,-1,-1)),(6,(1,0,-1,0,-1,0)),(2,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(4,(1,0,-1,1,-1,-1)),(1,(1,0,-1,1,0,-1)),(1,(1,0,-1,1,0,0)),(4,(1,0,0,-1,-1,0)),(6,(1,0,0,-1,0,1))]
def typedRow252 : LPoly := [(-2,(1,0,0,0,-1,-1)),(15,(1,0,0,0,-1,0)),(15,(1,0,0,0,0,0)),(6,(1,0,0,0,0,1)),(11,(1,0,0,1,-1,-1)),(6,(1,0,0,1,0,-1)),(8,(1,0,0,1,0,0)),(2,(1,0,1,-1,-1,0)),(1,(1,0,1,-1,0,1)),(-1,(1,0,1,0,-1,-1)),(6,(1,0,1,0,-1,0)),(2,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(4,(1,0,1,1,-1,-1)),(1,(1,0,1,1,0,-1)),(1,(1,0,1,1,0,0)),(1,(1,1,0,-1,0,1)),(5,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(1,(1,1,0,1,0,-1))]
def typedRow253 : LPoly := [(3,(1,1,0,1,0,0)),(1,(1,1,1,-1,0,1)),(5,(1,1,1,0,0,0)),(1,(1,1,1,0,0,1)),(1,(1,1,1,1,0,-1)),(3,(1,1,1,1,0,0))]
def SixPartition16R11PLVal : LPoly := ((typedRow249++typedRow250)++(typedRow251++(typedRow252++typedRow253)))

def typedRow254 : LPoly := [(93,(0,0,0,0,0,0)),(10,(0,0,0,0,0,1)),(5,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(5,(0,0,0,1,-1,-1)),(22,(0,0,0,1,0,-1)),(16,(0,0,0,1,0,0)),(5,(0,0,1,-1,0,0)),(7,(0,0,1,-1,0,1)),(1,(0,0,1,-1,1,1)),(1,(0,0,1,0,-1,-1)),(1,(0,0,1,0,-1,0)),(3,(0,0,1,0,0,-1)),(29,(0,0,1,0,0,0)),(3,(0,0,1,0,0,1)),(1,(0,0,1,0,1,0)),(1,(0,0,1,0,1,1)),(1,(0,0,1,1,-1,-1)),(7,(0,0,1,1,0,-1)),(5,(0,0,1,1,0,0))]
def typedRow255 : LPoly := [(3,(0,1,0,-1,0,0))]
def SixPartition16R11PRLLRaw : LPoly := (typedRow254++typedRow255)
def SixPartition16R11PRLLVal : LPoly := [(10,(0,0,0,0,0,1)),(5,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(5,(0,0,0,1,-1,-1)),(22,(0,0,0,1,0,-1)),(16,(0,0,0,1,0,0)),(5,(0,0,1,-1,0,0)),(7,(0,0,1,-1,0,1)),(1,(0,0,1,-1,1,1)),(1,(0,0,1,0,-1,-1)),(1,(0,0,1,0,-1,0)),(3,(0,0,1,0,0,-1)),(29,(0,0,1,0,0,0)),(3,(0,0,1,0,0,1)),(1,(0,0,1,0,1,0)),(1,(0,0,1,0,1,1)),(1,(0,0,1,1,-1,-1)),(7,(0,0,1,1,0,-1)),(5,(0,0,1,1,0,0)),(3,(0,1,0,-1,0,0))]

def typedRow256 : LPoly := [(1,(0,1,0,-1,0,1)),(-1,(0,1,0,-1,1,1)),(1,(0,1,0,0,0,-1)),(11,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(-1,(0,1,0,0,1,0)),(-2,(0,1,0,0,1,1)),(1,(0,1,0,1,0,-1)),(3,(0,1,0,1,0,0)),(2,(0,1,0,1,1,0)),(3,(0,1,1,-1,0,0)),(1,(0,1,1,-1,0,1)),(-1,(0,1,1,-1,1,1)),(1,(0,1,1,0,0,-1)),(11,(0,1,1,0,0,0)),(1,(0,1,1,0,0,1)),(-1,(0,1,1,0,1,0)),(-2,(0,1,1,0,1,1)),(1,(0,1,1,1,0,-1)),(3,(0,1,1,1,0,0))]
def typedRow257 : LPoly := [(2,(0,1,1,1,1,0)),(2,(1,-1,-1,-1,-1,0))]
def SixPartition16R11PRLRRaw : LPoly := (typedRow256++typedRow257)
def typedRow258 : LPoly := [(1,(0,1,0,-1,0,1)),(-1,(0,1,0,-1,1,1)),(1,(0,1,0,0,0,-1)),(11,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(-1,(0,1,0,0,1,0)),(-2,(0,1,0,0,1,1)),(1,(0,1,0,1,0,-1)),(3,(0,1,0,1,0,0)),(2,(0,1,0,1,1,0)),(3,(0,1,1,-1,0,0)),(1,(0,1,1,-1,0,1)),(-1,(0,1,1,-1,1,1)),(1,(0,1,1,0,0,-1)),(11,(0,1,1,0,0,0)),(1,(0,1,1,0,0,1)),(-1,(0,1,1,0,1,0)),(-2,(0,1,1,0,1,1)),(1,(0,1,1,1,0,-1)),(3,(0,1,1,1,0,0))]
def typedRow259 : LPoly := [(2,(0,1,1,1,1,0)),(2,(1,-1,-1,-1,-1,0))]
def SixPartition16R11PRLRVal : LPoly := (typedRow258++typedRow259)

def SixPartition16R11PRLRaw : LPoly := SixPartition16R11PRLLRaw++SixPartition16R11PRLRRaw
def typedRow260 : LPoly := [(10,(0,0,0,0,0,1)),(5,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(5,(0,0,0,1,-1,-1)),(22,(0,0,0,1,0,-1)),(16,(0,0,0,1,0,0)),(5,(0,0,1,-1,0,0)),(7,(0,0,1,-1,0,1)),(1,(0,0,1,-1,1,1)),(1,(0,0,1,0,-1,-1)),(1,(0,0,1,0,-1,0)),(3,(0,0,1,0,0,-1)),(29,(0,0,1,0,0,0)),(3,(0,0,1,0,0,1)),(1,(0,0,1,0,1,0)),(1,(0,0,1,0,1,1)),(1,(0,0,1,1,-1,-1)),(7,(0,0,1,1,0,-1)),(5,(0,0,1,1,0,0)),(3,(0,1,0,-1,0,0))]
def typedRow261 : LPoly := [(1,(0,1,0,-1,0,1)),(-1,(0,1,0,-1,1,1)),(1,(0,1,0,0,0,-1)),(11,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(-1,(0,1,0,0,1,0)),(-2,(0,1,0,0,1,1)),(1,(0,1,0,1,0,-1)),(3,(0,1,0,1,0,0)),(2,(0,1,0,1,1,0)),(3,(0,1,1,-1,0,0)),(1,(0,1,1,-1,0,1)),(-1,(0,1,1,-1,1,1)),(1,(0,1,1,0,0,-1)),(11,(0,1,1,0,0,0)),(1,(0,1,1,0,0,1)),(-1,(0,1,1,0,1,0)),(-2,(0,1,1,0,1,1)),(1,(0,1,1,1,0,-1)),(3,(0,1,1,1,0,0))]
def typedRow262 : LPoly := [(2,(0,1,1,1,1,0)),(2,(1,-1,-1,-1,-1,0))]
def SixPartition16R11PRLVal : LPoly := (typedRow260++(typedRow261++typedRow262))

def typedRow263 : LPoly := [(-1,(1,-1,-1,0,-1,-1)),(5,(1,-1,-1,0,-1,0)),(3,(1,-1,-1,1,-1,-1)),(2,(1,-1,0,-1,-1,0)),(-1,(1,-1,0,0,-1,-1)),(5,(1,-1,0,0,-1,0)),(3,(1,-1,0,1,-1,-1)),(2,(1,0,-1,-1,-1,0)),(1,(1,0,-1,-1,0,1)),(-1,(1,0,-1,0,-1,-1)),(6,(1,0,-1,0,-1,0)),(2,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(4,(1,0,-1,1,-1,-1)),(1,(1,0,-1,1,0,-1)),(1,(1,0,-1,1,0,0)),(4,(1,0,0,-1,-1,0)),(6,(1,0,0,-1,0,1)),(-2,(1,0,0,0,-1,-1)),(15,(1,0,0,0,-1,0))]
def typedRow264 : LPoly := [(15,(1,0,0,0,0,0)),(6,(1,0,0,0,0,1))]
def SixPartition16R11PRRLRaw : LPoly := (typedRow263++typedRow264)
def typedRow265 : LPoly := [(-1,(1,-1,-1,0,-1,-1)),(5,(1,-1,-1,0,-1,0)),(3,(1,-1,-1,1,-1,-1)),(2,(1,-1,0,-1,-1,0)),(-1,(1,-1,0,0,-1,-1)),(5,(1,-1,0,0,-1,0)),(3,(1,-1,0,1,-1,-1)),(2,(1,0,-1,-1,-1,0)),(1,(1,0,-1,-1,0,1)),(-1,(1,0,-1,0,-1,-1)),(6,(1,0,-1,0,-1,0)),(2,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(4,(1,0,-1,1,-1,-1)),(1,(1,0,-1,1,0,-1)),(1,(1,0,-1,1,0,0)),(4,(1,0,0,-1,-1,0)),(6,(1,0,0,-1,0,1)),(-2,(1,0,0,0,-1,-1)),(15,(1,0,0,0,-1,0))]
def typedRow266 : LPoly := [(15,(1,0,0,0,0,0)),(6,(1,0,0,0,0,1))]
def SixPartition16R11PRRLVal : LPoly := (typedRow265++typedRow266)

def typedRow267 : LPoly := [(11,(1,0,0,1,-1,-1)),(6,(1,0,0,1,0,-1)),(8,(1,0,0,1,0,0)),(2,(1,0,1,-1,-1,0)),(1,(1,0,1,-1,0,1)),(-1,(1,0,1,0,-1,-1)),(6,(1,0,1,0,-1,0)),(2,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(4,(1,0,1,1,-1,-1)),(1,(1,0,1,1,0,-1)),(1,(1,0,1,1,0,0)),(1,(1,1,0,-1,0,1)),(5,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(1,(1,1,0,1,0,-1)),(3,(1,1,0,1,0,0)),(1,(1,1,1,-1,0,1)),(5,(1,1,1,0,0,0)),(1,(1,1,1,0,0,1))]
def typedRow268 : LPoly := [(1,(1,1,1,1,0,-1)),(3,(1,1,1,1,0,0))]
def SixPartition16R11PRRRRaw : LPoly := (typedRow267++typedRow268)
def typedRow269 : LPoly := [(11,(1,0,0,1,-1,-1)),(6,(1,0,0,1,0,-1)),(8,(1,0,0,1,0,0)),(2,(1,0,1,-1,-1,0)),(1,(1,0,1,-1,0,1)),(-1,(1,0,1,0,-1,-1)),(6,(1,0,1,0,-1,0)),(2,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(4,(1,0,1,1,-1,-1)),(1,(1,0,1,1,0,-1)),(1,(1,0,1,1,0,0)),(1,(1,1,0,-1,0,1)),(5,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(1,(1,1,0,1,0,-1)),(3,(1,1,0,1,0,0)),(1,(1,1,1,-1,0,1)),(5,(1,1,1,0,0,0)),(1,(1,1,1,0,0,1))]
def typedRow270 : LPoly := [(1,(1,1,1,1,0,-1)),(3,(1,1,1,1,0,0))]
def SixPartition16R11PRRRVal : LPoly := (typedRow269++typedRow270)

def SixPartition16R11PRRRaw : LPoly := SixPartition16R11PRRLRaw++SixPartition16R11PRRRRaw
def typedRow271 : LPoly := [(-1,(1,-1,-1,0,-1,-1)),(5,(1,-1,-1,0,-1,0)),(3,(1,-1,-1,1,-1,-1)),(2,(1,-1,0,-1,-1,0)),(-1,(1,-1,0,0,-1,-1)),(5,(1,-1,0,0,-1,0)),(3,(1,-1,0,1,-1,-1)),(2,(1,0,-1,-1,-1,0)),(1,(1,0,-1,-1,0,1)),(-1,(1,0,-1,0,-1,-1)),(6,(1,0,-1,0,-1,0)),(2,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(4,(1,0,-1,1,-1,-1)),(1,(1,0,-1,1,0,-1)),(1,(1,0,-1,1,0,0)),(4,(1,0,0,-1,-1,0)),(6,(1,0,0,-1,0,1)),(-2,(1,0,0,0,-1,-1)),(15,(1,0,0,0,-1,0))]
def typedRow272 : LPoly := [(15,(1,0,0,0,0,0)),(6,(1,0,0,0,0,1)),(11,(1,0,0,1,-1,-1)),(6,(1,0,0,1,0,-1)),(8,(1,0,0,1,0,0)),(2,(1,0,1,-1,-1,0)),(1,(1,0,1,-1,0,1)),(-1,(1,0,1,0,-1,-1)),(6,(1,0,1,0,-1,0)),(2,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(4,(1,0,1,1,-1,-1)),(1,(1,0,1,1,0,-1)),(1,(1,0,1,1,0,0)),(1,(1,1,0,-1,0,1)),(5,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(1,(1,1,0,1,0,-1)),(3,(1,1,0,1,0,0)),(1,(1,1,1,-1,0,1))]
def typedRow273 : LPoly := [(5,(1,1,1,0,0,0)),(1,(1,1,1,0,0,1)),(1,(1,1,1,1,0,-1)),(3,(1,1,1,1,0,0))]
def SixPartition16R11PRRVal : LPoly := (typedRow271++(typedRow272++typedRow273))

def SixPartition16R11PRRaw : LPoly := SixPartition16R11PRLRaw++SixPartition16R11PRRRaw
def typedRow274 : LPoly := [(10,(0,0,0,0,0,1)),(5,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(5,(0,0,0,1,-1,-1)),(22,(0,0,0,1,0,-1)),(16,(0,0,0,1,0,0)),(5,(0,0,1,-1,0,0)),(7,(0,0,1,-1,0,1)),(1,(0,0,1,-1,1,1)),(1,(0,0,1,0,-1,-1)),(1,(0,0,1,0,-1,0)),(3,(0,0,1,0,0,-1)),(29,(0,0,1,0,0,0)),(3,(0,0,1,0,0,1)),(1,(0,0,1,0,1,0)),(1,(0,0,1,0,1,1)),(1,(0,0,1,1,-1,-1)),(7,(0,0,1,1,0,-1)),(5,(0,0,1,1,0,0)),(3,(0,1,0,-1,0,0))]
def typedRow275 : LPoly := [(1,(0,1,0,-1,0,1)),(-1,(0,1,0,-1,1,1)),(1,(0,1,0,0,0,-1)),(11,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(-1,(0,1,0,0,1,0)),(-2,(0,1,0,0,1,1)),(1,(0,1,0,1,0,-1)),(3,(0,1,0,1,0,0)),(2,(0,1,0,1,1,0)),(3,(0,1,1,-1,0,0)),(1,(0,1,1,-1,0,1)),(-1,(0,1,1,-1,1,1)),(1,(0,1,1,0,0,-1)),(11,(0,1,1,0,0,0)),(1,(0,1,1,0,0,1)),(-1,(0,1,1,0,1,0)),(-2,(0,1,1,0,1,1)),(1,(0,1,1,1,0,-1)),(3,(0,1,1,1,0,0))]
def typedRow276 : LPoly := [(2,(0,1,1,1,1,0)),(2,(1,-1,-1,-1,-1,0)),(-1,(1,-1,-1,0,-1,-1)),(5,(1,-1,-1,0,-1,0)),(3,(1,-1,-1,1,-1,-1)),(2,(1,-1,0,-1,-1,0)),(-1,(1,-1,0,0,-1,-1)),(5,(1,-1,0,0,-1,0)),(3,(1,-1,0,1,-1,-1)),(2,(1,0,-1,-1,-1,0)),(1,(1,0,-1,-1,0,1)),(-1,(1,0,-1,0,-1,-1)),(6,(1,0,-1,0,-1,0)),(2,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(4,(1,0,-1,1,-1,-1)),(1,(1,0,-1,1,0,-1)),(1,(1,0,-1,1,0,0)),(4,(1,0,0,-1,-1,0)),(6,(1,0,0,-1,0,1))]
def typedRow277 : LPoly := [(-2,(1,0,0,0,-1,-1)),(15,(1,0,0,0,-1,0)),(15,(1,0,0,0,0,0)),(6,(1,0,0,0,0,1)),(11,(1,0,0,1,-1,-1)),(6,(1,0,0,1,0,-1)),(8,(1,0,0,1,0,0)),(2,(1,0,1,-1,-1,0)),(1,(1,0,1,-1,0,1)),(-1,(1,0,1,0,-1,-1)),(6,(1,0,1,0,-1,0)),(2,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(4,(1,0,1,1,-1,-1)),(1,(1,0,1,1,0,-1)),(1,(1,0,1,1,0,0)),(1,(1,1,0,-1,0,1)),(5,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(1,(1,1,0,1,0,-1))]
def typedRow278 : LPoly := [(3,(1,1,0,1,0,0)),(1,(1,1,1,-1,0,1)),(5,(1,1,1,0,0,0)),(1,(1,1,1,0,0,1)),(1,(1,1,1,1,0,-1)),(3,(1,1,1,1,0,0))]
def SixPartition16R11PRVal : LPoly := ((typedRow274++typedRow275)++(typedRow276++(typedRow277++typedRow278)))

def SixPartition16R11PRaw : LPoly := SixPartition16R11PLRaw++SixPartition16R11PRRaw
def typedRow279 : LPoly := [(20,(0,0,0,0,0,1)),(10,(0,0,0,0,1,0)),(10,(0,0,0,0,1,1)),(10,(0,0,0,1,-1,-1)),(44,(0,0,0,1,0,-1)),(32,(0,0,0,1,0,0)),(10,(0,0,1,-1,0,0)),(14,(0,0,1,-1,0,1)),(2,(0,0,1,-1,1,1)),(2,(0,0,1,0,-1,-1)),(2,(0,0,1,0,-1,0)),(6,(0,0,1,0,0,-1)),(58,(0,0,1,0,0,0)),(6,(0,0,1,0,0,1)),(2,(0,0,1,0,1,0)),(2,(0,0,1,0,1,1)),(2,(0,0,1,1,-1,-1)),(14,(0,0,1,1,0,-1)),(10,(0,0,1,1,0,0)),(6,(0,1,0,-1,0,0))]
def typedRow280 : LPoly := [(2,(0,1,0,-1,0,1)),(-2,(0,1,0,-1,1,1)),(2,(0,1,0,0,0,-1)),(22,(0,1,0,0,0,0)),(2,(0,1,0,0,0,1)),(-2,(0,1,0,0,1,0)),(-4,(0,1,0,0,1,1)),(2,(0,1,0,1,0,-1)),(6,(0,1,0,1,0,0)),(4,(0,1,0,1,1,0)),(6,(0,1,1,-1,0,0)),(2,(0,1,1,-1,0,1)),(-2,(0,1,1,-1,1,1)),(2,(0,1,1,0,0,-1)),(22,(0,1,1,0,0,0)),(2,(0,1,1,0,0,1)),(-2,(0,1,1,0,1,0)),(-4,(0,1,1,0,1,1)),(2,(0,1,1,1,0,-1)),(6,(0,1,1,1,0,0))]
def typedRow281 : LPoly := [(4,(0,1,1,1,1,0)),(4,(1,-1,-1,-1,-1,0)),(-2,(1,-1,-1,0,-1,-1)),(10,(1,-1,-1,0,-1,0)),(6,(1,-1,-1,1,-1,-1)),(4,(1,-1,0,-1,-1,0)),(-2,(1,-1,0,0,-1,-1)),(10,(1,-1,0,0,-1,0)),(6,(1,-1,0,1,-1,-1)),(4,(1,0,-1,-1,-1,0)),(2,(1,0,-1,-1,0,1)),(-2,(1,0,-1,0,-1,-1)),(12,(1,0,-1,0,-1,0)),(4,(1,0,-1,0,0,0)),(2,(1,0,-1,0,0,1)),(8,(1,0,-1,1,-1,-1)),(2,(1,0,-1,1,0,-1)),(2,(1,0,-1,1,0,0)),(8,(1,0,0,-1,-1,0)),(12,(1,0,0,-1,0,1))]
def typedRow282 : LPoly := [(-4,(1,0,0,0,-1,-1)),(30,(1,0,0,0,-1,0)),(30,(1,0,0,0,0,0)),(12,(1,0,0,0,0,1)),(22,(1,0,0,1,-1,-1)),(12,(1,0,0,1,0,-1)),(16,(1,0,0,1,0,0)),(4,(1,0,1,-1,-1,0)),(2,(1,0,1,-1,0,1)),(-2,(1,0,1,0,-1,-1)),(12,(1,0,1,0,-1,0)),(4,(1,0,1,0,0,0)),(2,(1,0,1,0,0,1)),(8,(1,0,1,1,-1,-1)),(2,(1,0,1,1,0,-1)),(2,(1,0,1,1,0,0)),(2,(1,1,0,-1,0,1)),(10,(1,1,0,0,0,0)),(2,(1,1,0,0,0,1)),(2,(1,1,0,1,0,-1))]
def typedRow283 : LPoly := [(6,(1,1,0,1,0,0)),(2,(1,1,1,-1,0,1)),(10,(1,1,1,0,0,0)),(2,(1,1,1,0,0,1)),(2,(1,1,1,1,0,-1)),(6,(1,1,1,1,0,0))]
def SixPartition16R11PVal : LPoly := ((typedRow279++typedRow280)++(typedRow281++(typedRow282++typedRow283)))

def typedRow284 : LPoly := [(8,(0,0,0,1,0,-1)),(8,(1,0,0,-1,-1,0)),(-4,(1,0,0,0,-1,-1)),(4,(0,0,0,0,0,1)),(4,(-1,0,-1,0,1,0)),(-2,(-1,0,-1,0,1,1)),(4,(0,0,0,0,0,-1)),(4,(1,0,-1,0,-1,0)),(-2,(1,0,-1,0,-1,-1)),(4,(0,0,0,1,0,-1)),(4,(1,-1,0,-1,-1,0)),(-2,(1,-1,0,0,-1,-1)),(4,(0,0,0,0,0,-1)),(4,(1,-1,-1,0,-1,0)),(-2,(1,-1,-1,0,-1,-1)),(4,(0,-1,0,0,0,0)),(4,(0,0,0,0,-1,0)),(-2,(0,-1,0,0,-1,0)),(4,(0,-1,0,0,0,0)),(4,(0,0,0,1,-1,-1))]
def typedRow285 : LPoly := [(-2,(0,-1,0,1,-1,-1)),(8,(1,-1,0,0,-1,0)),(8,(-1,0,0,0,0,-1)),(-4,(0,-1,0,0,-1,-1)),(4,(0,-1,-1,0,0,0)),(4,(0,0,0,0,-1,0))]
def SixPartition16R11QLLRaw : LPoly := (typedRow284++typedRow285)
def typedRow286 : LPoly := [(12,(0,0,0,0,0,1)),(8,(0,0,0,0,1,0)),(4,(0,0,0,1,-1,-1)),(12,(0,0,0,1,0,-1)),(-2,(0,1,0,-1,1,1)),(8,(0,1,0,0,0,0)),(-2,(0,1,0,0,1,0)),(-4,(0,1,0,0,1,1)),(4,(0,1,1,0,0,0)),(-2,(1,-1,-1,0,-1,-1)),(4,(1,-1,-1,0,-1,0)),(4,(1,-1,0,-1,-1,0)),(-2,(1,-1,0,0,-1,-1)),(8,(1,-1,0,0,-1,0)),(-2,(1,0,-1,0,-1,-1)),(4,(1,0,-1,0,-1,0)),(8,(1,0,0,-1,-1,0)),(-4,(1,0,0,0,-1,-1)),(8,(1,0,0,0,0,1)),(-2,(1,0,1,0,-1,-1))]
def typedRow287 : LPoly := [(4,(1,0,1,0,-1,0))]
def SixPartition16R11QLLVal : LPoly := (typedRow286++typedRow287)

def typedRow288 : LPoly := [(-2,(0,-1,-1,0,-1,0)),(4,(1,0,0,1,-1,-1)),(4,(-1,-1,-1,0,0,0)),(-2,(0,-1,-1,1,-1,-1)),(8,(0,-1,-1,0,0,0)),(8,(0,0,0,0,-1,-1)),(-4,(0,-1,-1,0,-1,-1)),(32,(0,0,0,1,0,-1)),(30,(1,0,0,0,-1,0)),(18,(1,0,0,1,-1,-1)),(32,(0,0,0,-1,0,0)),(8,(0,0,0,0,0,-1)),(4,(-1,0,-1,1,1,0)),(6,(0,0,-1,0,0,1)),(10,(0,0,-1,1,0,0)),(8,(-1,0,-1,-1,1,1)),(8,(-1,0,-1,0,1,0)),(14,(0,0,-1,-1,0,1)),(58,(0,0,-1,0,0,0)),(14,(0,0,-1,1,0,-1))]
def typedRow289 : LPoly := [(8,(1,0,-1,0,-1,0)),(8,(1,0,-1,1,-1,-1)),(10,(0,0,-1,-1,0,0)),(6,(0,0,-1,0,0,-1)),(4,(1,0,-1,-1,-1,0)),(2,(0,-1,0,0,0,1)),(6,(0,-1,0,1,0,0))]
def SixPartition16R11QLRRaw : LPoly := (typedRow288++typedRow289)
def typedRow290 : LPoly := [(8,(0,0,0,0,0,1)),(8,(0,0,0,0,1,1)),(32,(0,0,0,1,0,-1)),(32,(0,0,0,1,0,0)),(10,(0,0,1,-1,0,0)),(14,(0,0,1,-1,0,1)),(6,(0,0,1,0,0,-1)),(58,(0,0,1,0,0,0)),(6,(0,0,1,0,0,1)),(14,(0,0,1,1,0,-1)),(10,(0,0,1,1,0,0)),(6,(0,1,0,-1,0,0)),(2,(0,1,0,0,0,-1)),(-2,(0,1,1,-1,1,1)),(8,(0,1,1,0,0,0)),(-2,(0,1,1,0,1,0)),(-4,(0,1,1,0,1,1)),(4,(1,0,-1,-1,-1,0)),(8,(1,0,-1,0,-1,0)),(8,(1,0,-1,1,-1,-1))]
def typedRow291 : LPoly := [(30,(1,0,0,0,-1,0)),(22,(1,0,0,1,-1,-1)),(4,(1,0,1,-1,-1,0)),(8,(1,0,1,0,-1,0)),(8,(1,0,1,1,-1,-1)),(4,(1,1,1,0,0,0))]
def SixPartition16R11QLRVal : LPoly := (typedRow290++typedRow291)

def SixPartition16R11QLRaw : LPoly := SixPartition16R11QLLRaw++SixPartition16R11QLRRaw
def typedRow292 : LPoly := [(20,(0,0,0,0,0,1)),(8,(0,0,0,0,1,0)),(8,(0,0,0,0,1,1)),(4,(0,0,0,1,-1,-1)),(44,(0,0,0,1,0,-1)),(32,(0,0,0,1,0,0)),(10,(0,0,1,-1,0,0)),(14,(0,0,1,-1,0,1)),(6,(0,0,1,0,0,-1)),(58,(0,0,1,0,0,0)),(6,(0,0,1,0,0,1)),(14,(0,0,1,1,0,-1)),(10,(0,0,1,1,0,0)),(6,(0,1,0,-1,0,0)),(-2,(0,1,0,-1,1,1)),(2,(0,1,0,0,0,-1)),(8,(0,1,0,0,0,0)),(-2,(0,1,0,0,1,0)),(-4,(0,1,0,0,1,1)),(-2,(0,1,1,-1,1,1))]
def typedRow293 : LPoly := [(12,(0,1,1,0,0,0)),(-2,(0,1,1,0,1,0)),(-4,(0,1,1,0,1,1)),(-2,(1,-1,-1,0,-1,-1)),(4,(1,-1,-1,0,-1,0)),(4,(1,-1,0,-1,-1,0)),(-2,(1,-1,0,0,-1,-1)),(8,(1,-1,0,0,-1,0)),(4,(1,0,-1,-1,-1,0)),(-2,(1,0,-1,0,-1,-1)),(12,(1,0,-1,0,-1,0)),(8,(1,0,-1,1,-1,-1)),(8,(1,0,0,-1,-1,0)),(-4,(1,0,0,0,-1,-1)),(30,(1,0,0,0,-1,0)),(8,(1,0,0,0,0,1)),(22,(1,0,0,1,-1,-1)),(4,(1,0,1,-1,-1,0)),(-2,(1,0,1,0,-1,-1)),(12,(1,0,1,0,-1,0))]
def typedRow294 : LPoly := [(8,(1,0,1,1,-1,-1)),(4,(1,1,1,0,0,0))]
def SixPartition16R11QLVal : LPoly := (typedRow292++(typedRow293++typedRow294))

def typedRow295 : LPoly := [(2,(0,-1,0,-1,0,1)),(14,(0,-1,0,0,0,0)),(2,(0,-1,0,1,0,-1)),(2,(1,-1,0,0,-1,0)),(6,(1,-1,0,1,-1,-1)),(6,(0,-1,0,-1,0,0)),(2,(0,-1,0,0,0,-1)),(2,(0,-1,-1,0,0,1)),(6,(0,-1,-1,1,0,0)),(2,(0,-1,-1,-1,0,1)),(10,(0,-1,-1,0,0,0)),(2,(0,-1,-1,1,0,-1)),(6,(1,-1,-1,0,-1,0)),(6,(1,-1,-1,1,-1,-1)),(6,(0,-1,-1,-1,0,0)),(2,(0,-1,-1,0,0,-1)),(4,(1,-1,-1,-1,-1,0)),(2,(-1,0,1,-1,0,1)),(4,(-1,0,1,0,0,0)),(2,(-1,0,1,1,0,-1))]
def typedRow296 : LPoly := [(2,(0,0,1,0,-1,0)),(2,(0,0,1,1,-1,-1)),(2,(-1,0,1,-1,0,0)),(2,(-1,0,1,0,0,-1)),(2,(0,0,1,0,-1,-1)),(12,(-1,0,0,-1,0,1))]
def SixPartition16R11QRLRaw : LPoly := (typedRow295++typedRow296)
def typedRow297 : LPoly := [(2,(0,0,1,0,-1,-1)),(2,(0,0,1,0,-1,0)),(2,(0,0,1,1,-1,-1)),(2,(0,1,0,-1,0,1)),(14,(0,1,0,0,0,0)),(2,(0,1,0,0,0,1)),(2,(0,1,0,1,0,-1)),(6,(0,1,0,1,0,0)),(6,(0,1,1,-1,0,0)),(2,(0,1,1,-1,0,1)),(2,(0,1,1,0,0,-1)),(10,(0,1,1,0,0,0)),(2,(0,1,1,0,0,1)),(2,(0,1,1,1,0,-1)),(6,(0,1,1,1,0,0)),(4,(1,-1,-1,-1,-1,0)),(6,(1,-1,-1,0,-1,0)),(6,(1,-1,-1,1,-1,-1)),(2,(1,-1,0,0,-1,0)),(6,(1,-1,0,1,-1,-1))]
def typedRow298 : LPoly := [(2,(1,0,-1,-1,0,1)),(4,(1,0,-1,0,0,0)),(2,(1,0,-1,0,0,1)),(2,(1,0,-1,1,0,-1)),(2,(1,0,-1,1,0,0)),(12,(1,0,0,1,0,-1))]
def SixPartition16R11QRLVal : LPoly := (typedRow297++typedRow298)

def typedRow299 : LPoly := [(30,(-1,0,0,0,0,0)),(12,(-1,0,0,1,0,-1)),(2,(0,0,0,0,-1,0)),(6,(0,0,0,1,-1,-1)),(16,(-1,0,0,-1,0,0)),(4,(-1,0,0,0,0,-1)),(2,(0,0,0,0,-1,-1)),(2,(-1,0,-1,-1,0,1)),(4,(-1,0,-1,0,0,0)),(2,(-1,0,-1,1,0,-1)),(2,(0,0,-1,0,-1,0)),(2,(0,0,-1,1,-1,-1)),(2,(-1,0,-1,-1,0,0)),(2,(-1,0,-1,0,0,-1)),(2,(0,0,-1,0,-1,-1)),(2,(-1,-1,0,-1,0,1)),(10,(-1,-1,0,0,0,0)),(2,(-1,-1,0,1,0,-1)),(6,(-1,-1,0,-1,0,0)),(2,(-1,-1,0,0,0,-1))]
def typedRow300 : LPoly := [(4,(0,-1,0,-1,-1,0)),(2,(-1,-1,-1,-1,0,1)),(6,(-1,-1,-1,0,0,0)),(2,(-1,-1,-1,1,0,-1)),(6,(-1,-1,-1,-1,0,0)),(2,(-1,-1,-1,0,0,-1)),(4,(0,-1,-1,-1,-1,0))]
def SixPartition16R11QRRRaw : LPoly := (typedRow299++typedRow300)
def typedRow301 : LPoly := [(2,(0,0,0,0,1,0)),(2,(0,0,0,0,1,1)),(6,(0,0,0,1,-1,-1)),(2,(0,0,1,-1,1,1)),(2,(0,0,1,0,1,0)),(2,(0,0,1,0,1,1)),(4,(0,1,0,1,1,0)),(4,(0,1,1,1,1,0)),(12,(1,0,0,-1,0,1)),(30,(1,0,0,0,0,0)),(4,(1,0,0,0,0,1)),(16,(1,0,0,1,0,0)),(2,(1,0,1,-1,0,1)),(4,(1,0,1,0,0,0)),(2,(1,0,1,0,0,1)),(2,(1,0,1,1,0,-1)),(2,(1,0,1,1,0,0)),(2,(1,1,0,-1,0,1)),(10,(1,1,0,0,0,0)),(2,(1,1,0,0,0,1))]
def typedRow302 : LPoly := [(2,(1,1,0,1,0,-1)),(6,(1,1,0,1,0,0)),(2,(1,1,1,-1,0,1)),(6,(1,1,1,0,0,0)),(2,(1,1,1,0,0,1)),(2,(1,1,1,1,0,-1)),(6,(1,1,1,1,0,0))]
def SixPartition16R11QRRVal : LPoly := (typedRow301++typedRow302)

def SixPartition16R11QRRaw : LPoly := SixPartition16R11QRLRaw++SixPartition16R11QRRRaw
def typedRow303 : LPoly := [(2,(0,0,0,0,1,0)),(2,(0,0,0,0,1,1)),(6,(0,0,0,1,-1,-1)),(2,(0,0,1,-1,1,1)),(2,(0,0,1,0,-1,-1)),(2,(0,0,1,0,-1,0)),(2,(0,0,1,0,1,0)),(2,(0,0,1,0,1,1)),(2,(0,0,1,1,-1,-1)),(2,(0,1,0,-1,0,1)),(14,(0,1,0,0,0,0)),(2,(0,1,0,0,0,1)),(2,(0,1,0,1,0,-1)),(6,(0,1,0,1,0,0)),(4,(0,1,0,1,1,0)),(6,(0,1,1,-1,0,0)),(2,(0,1,1,-1,0,1)),(2,(0,1,1,0,0,-1)),(10,(0,1,1,0,0,0)),(2,(0,1,1,0,0,1))]
def typedRow304 : LPoly := [(2,(0,1,1,1,0,-1)),(6,(0,1,1,1,0,0)),(4,(0,1,1,1,1,0)),(4,(1,-1,-1,-1,-1,0)),(6,(1,-1,-1,0,-1,0)),(6,(1,-1,-1,1,-1,-1)),(2,(1,-1,0,0,-1,0)),(6,(1,-1,0,1,-1,-1)),(2,(1,0,-1,-1,0,1)),(4,(1,0,-1,0,0,0)),(2,(1,0,-1,0,0,1)),(2,(1,0,-1,1,0,-1)),(2,(1,0,-1,1,0,0)),(12,(1,0,0,-1,0,1)),(30,(1,0,0,0,0,0)),(4,(1,0,0,0,0,1)),(12,(1,0,0,1,0,-1)),(16,(1,0,0,1,0,0)),(2,(1,0,1,-1,0,1)),(4,(1,0,1,0,0,0))]
def typedRow305 : LPoly := [(2,(1,0,1,0,0,1)),(2,(1,0,1,1,0,-1)),(2,(1,0,1,1,0,0)),(2,(1,1,0,-1,0,1)),(10,(1,1,0,0,0,0)),(2,(1,1,0,0,0,1)),(2,(1,1,0,1,0,-1)),(6,(1,1,0,1,0,0)),(2,(1,1,1,-1,0,1)),(6,(1,1,1,0,0,0)),(2,(1,1,1,0,0,1)),(2,(1,1,1,1,0,-1)),(6,(1,1,1,1,0,0))]
def SixPartition16R11QRVal : LPoly := (typedRow303++(typedRow304++typedRow305))

def SixPartition16R11QRaw : LPoly := SixPartition16R11QLRaw++SixPartition16R11QRRaw
def typedRow306 : LPoly := [(20,(0,0,0,0,0,1)),(10,(0,0,0,0,1,0)),(10,(0,0,0,0,1,1)),(10,(0,0,0,1,-1,-1)),(44,(0,0,0,1,0,-1)),(32,(0,0,0,1,0,0)),(10,(0,0,1,-1,0,0)),(14,(0,0,1,-1,0,1)),(2,(0,0,1,-1,1,1)),(2,(0,0,1,0,-1,-1)),(2,(0,0,1,0,-1,0)),(6,(0,0,1,0,0,-1)),(58,(0,0,1,0,0,0)),(6,(0,0,1,0,0,1)),(2,(0,0,1,0,1,0)),(2,(0,0,1,0,1,1)),(2,(0,0,1,1,-1,-1)),(14,(0,0,1,1,0,-1)),(10,(0,0,1,1,0,0)),(6,(0,1,0,-1,0,0))]
def typedRow307 : LPoly := [(2,(0,1,0,-1,0,1)),(-2,(0,1,0,-1,1,1)),(2,(0,1,0,0,0,-1)),(22,(0,1,0,0,0,0)),(2,(0,1,0,0,0,1)),(-2,(0,1,0,0,1,0)),(-4,(0,1,0,0,1,1)),(2,(0,1,0,1,0,-1)),(6,(0,1,0,1,0,0)),(4,(0,1,0,1,1,0)),(6,(0,1,1,-1,0,0)),(2,(0,1,1,-1,0,1)),(-2,(0,1,1,-1,1,1)),(2,(0,1,1,0,0,-1)),(22,(0,1,1,0,0,0)),(2,(0,1,1,0,0,1)),(-2,(0,1,1,0,1,0)),(-4,(0,1,1,0,1,1)),(2,(0,1,1,1,0,-1)),(6,(0,1,1,1,0,0))]
def typedRow308 : LPoly := [(4,(0,1,1,1,1,0)),(4,(1,-1,-1,-1,-1,0)),(-2,(1,-1,-1,0,-1,-1)),(10,(1,-1,-1,0,-1,0)),(6,(1,-1,-1,1,-1,-1)),(4,(1,-1,0,-1,-1,0)),(-2,(1,-1,0,0,-1,-1)),(10,(1,-1,0,0,-1,0)),(6,(1,-1,0,1,-1,-1)),(4,(1,0,-1,-1,-1,0)),(2,(1,0,-1,-1,0,1)),(-2,(1,0,-1,0,-1,-1)),(12,(1,0,-1,0,-1,0)),(4,(1,0,-1,0,0,0)),(2,(1,0,-1,0,0,1)),(8,(1,0,-1,1,-1,-1)),(2,(1,0,-1,1,0,-1)),(2,(1,0,-1,1,0,0)),(8,(1,0,0,-1,-1,0)),(12,(1,0,0,-1,0,1))]
def typedRow309 : LPoly := [(-4,(1,0,0,0,-1,-1)),(30,(1,0,0,0,-1,0)),(30,(1,0,0,0,0,0)),(12,(1,0,0,0,0,1)),(22,(1,0,0,1,-1,-1)),(12,(1,0,0,1,0,-1)),(16,(1,0,0,1,0,0)),(4,(1,0,1,-1,-1,0)),(2,(1,0,1,-1,0,1)),(-2,(1,0,1,0,-1,-1)),(12,(1,0,1,0,-1,0)),(4,(1,0,1,0,0,0)),(2,(1,0,1,0,0,1)),(8,(1,0,1,1,-1,-1)),(2,(1,0,1,1,0,-1)),(2,(1,0,1,1,0,0)),(2,(1,1,0,-1,0,1)),(10,(1,1,0,0,0,0)),(2,(1,1,0,0,0,1)),(2,(1,1,0,1,0,-1))]
def typedRow310 : LPoly := [(6,(1,1,0,1,0,0)),(2,(1,1,1,-1,0,1)),(10,(1,1,1,0,0,0)),(2,(1,1,1,0,0,1)),(2,(1,1,1,1,0,-1)),(6,(1,1,1,1,0,0))]
def SixPartition16R11QVal : LPoly := ((typedRow306++typedRow307)++(typedRow308++(typedRow309++typedRow310)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R11PLLLEq : normGapFuel 170 SixPartition16R11PLLLRaw = SixPartition16R11PLLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R11PLLREq : normGapFuel 170 SixPartition16R11PLLRRaw = SixPartition16R11PLLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R11PLLEq : normGapFuel 171 SixPartition16R11PLLRaw = SixPartition16R11PLLVal := by
  change addLP (normGapFuel 170 SixPartition16R11PLLLRaw) (normGapFuel 170 SixPartition16R11PLLRRaw) = SixPartition16R11PLLVal
  rw [SixPartition16R11PLLLEq,SixPartition16R11PLLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R11PLRLEq : normGapFuel 170 SixPartition16R11PLRLRaw = SixPartition16R11PLRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R11PLRREq : normGapFuel 170 SixPartition16R11PLRRRaw = SixPartition16R11PLRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R11PLREq : normGapFuel 171 SixPartition16R11PLRRaw = SixPartition16R11PLRVal := by
  change addLP (normGapFuel 170 SixPartition16R11PLRLRaw) (normGapFuel 170 SixPartition16R11PLRRRaw) = SixPartition16R11PLRVal
  rw [SixPartition16R11PLRLEq,SixPartition16R11PLRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R11PLEq : normGapFuel 172 SixPartition16R11PLRaw = SixPartition16R11PLVal := by
  change addLP (normGapFuel 171 SixPartition16R11PLLRaw) (normGapFuel 171 SixPartition16R11PLRRaw) = SixPartition16R11PLVal
  rw [SixPartition16R11PLLEq,SixPartition16R11PLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R11PRLLEq : normGapFuel 170 SixPartition16R11PRLLRaw = SixPartition16R11PRLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R11PRLREq : normGapFuel 170 SixPartition16R11PRLRRaw = SixPartition16R11PRLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R11PRLEq : normGapFuel 171 SixPartition16R11PRLRaw = SixPartition16R11PRLVal := by
  change addLP (normGapFuel 170 SixPartition16R11PRLLRaw) (normGapFuel 170 SixPartition16R11PRLRRaw) = SixPartition16R11PRLVal
  rw [SixPartition16R11PRLLEq,SixPartition16R11PRLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R11PRRLEq : normGapFuel 170 SixPartition16R11PRRLRaw = SixPartition16R11PRRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R11PRRREq : normGapFuel 170 SixPartition16R11PRRRRaw = SixPartition16R11PRRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R11PRREq : normGapFuel 171 SixPartition16R11PRRRaw = SixPartition16R11PRRVal := by
  change addLP (normGapFuel 170 SixPartition16R11PRRLRaw) (normGapFuel 170 SixPartition16R11PRRRRaw) = SixPartition16R11PRRVal
  rw [SixPartition16R11PRRLEq,SixPartition16R11PRRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R11PREq : normGapFuel 172 SixPartition16R11PRRaw = SixPartition16R11PRVal := by
  change addLP (normGapFuel 171 SixPartition16R11PRLRaw) (normGapFuel 171 SixPartition16R11PRRRaw) = SixPartition16R11PRVal
  rw [SixPartition16R11PRLEq,SixPartition16R11PRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R11PEq : normGapFuel 173 SixPartition16R11PRaw = SixPartition16R11PVal := by
  change addLP (normGapFuel 172 SixPartition16R11PLRaw) (normGapFuel 172 SixPartition16R11PRRaw) = SixPartition16R11PVal
  rw [SixPartition16R11PLEq,SixPartition16R11PREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R11QLLEq : normGapFuel 104 SixPartition16R11QLLRaw = SixPartition16R11QLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R11QLREq : normGapFuel 104 SixPartition16R11QLRRaw = SixPartition16R11QLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R11QLEq : normGapFuel 105 SixPartition16R11QLRaw = SixPartition16R11QLVal := by
  change addLP (normGapFuel 104 SixPartition16R11QLLRaw) (normGapFuel 104 SixPartition16R11QLRRaw) = SixPartition16R11QLVal
  rw [SixPartition16R11QLLEq,SixPartition16R11QLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R11QRLEq : normGapFuel 104 SixPartition16R11QRLRaw = SixPartition16R11QRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R11QRREq : normGapFuel 104 SixPartition16R11QRRRaw = SixPartition16R11QRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R11QREq : normGapFuel 105 SixPartition16R11QRRaw = SixPartition16R11QRVal := by
  change addLP (normGapFuel 104 SixPartition16R11QRLRaw) (normGapFuel 104 SixPartition16R11QRRRaw) = SixPartition16R11QRVal
  rw [SixPartition16R11QRLEq,SixPartition16R11QRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition16R11QEq : normGapFuel 106 SixPartition16R11QRaw = SixPartition16R11QVal := by
  change addLP (normGapFuel 105 SixPartition16R11QLRaw) (normGapFuel 105 SixPartition16R11QRRaw) = SixPartition16R11QVal
  rw [SixPartition16R11QLEq,SixPartition16R11QREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap16CompRow11 : normGapLP SixGap16Row11=normGapLP (compLP SixGap16CertRow11.1 SixGap16CertRow11.2) := by
  change normGapFuel 173 SixPartition16R11PRaw=normGapFuel 106 SixPartition16R11QRaw
  rw [SixPartition16R11PEq,SixPartition16R11QEq]
  rfl

def SixGap16UP : UPoly := [(0, SixGap16Row0),(1, SixGap16Row1),(2, SixGap16Row2),(3, SixGap16Row3),(4, SixGap16Row4),(5, SixGap16Row5),(6, SixGap16Row6),(7, SixGap16Row7),(8, SixGap16Row8),(9, SixGap16Row9),(10, SixGap16Row10),(11, SixGap16Row11)]
def SixGap16Cert : List CertRow := [SixGap16CertRow0, SixGap16CertRow1, SixGap16CertRow2, SixGap16CertRow3, SixGap16CertRow4, SixGap16CertRow5, SixGap16CertRow6, SixGap16CertRow7, SixGap16CertRow8, SixGap16CertRow9, SixGap16CertRow10, SixGap16CertRow11]
set_option maxRecDepth 8192 in
lemma SixGap16CompEq : normUP SixGap16UP = normCert SixGap16Cert := by
  change [normGapLP SixGap16Row0, normGapLP SixGap16Row1, normGapLP SixGap16Row2, normGapLP SixGap16Row3, normGapLP SixGap16Row4, normGapLP SixGap16Row5, normGapLP SixGap16Row6, normGapLP SixGap16Row7, normGapLP SixGap16Row8, normGapLP SixGap16Row9, normGapLP SixGap16Row10, normGapLP SixGap16Row11] =
    [normGapLP (compLP SixGap16CertRow0.1 SixGap16CertRow0.2), normGapLP (compLP SixGap16CertRow1.1 SixGap16CertRow1.2), normGapLP (compLP SixGap16CertRow2.1 SixGap16CertRow2.2), normGapLP (compLP SixGap16CertRow3.1 SixGap16CertRow3.2), normGapLP (compLP SixGap16CertRow4.1 SixGap16CertRow4.2), normGapLP (compLP SixGap16CertRow5.1 SixGap16CertRow5.2), normGapLP (compLP SixGap16CertRow6.1 SixGap16CertRow6.2), normGapLP (compLP SixGap16CertRow7.1 SixGap16CertRow7.2), normGapLP (compLP SixGap16CertRow8.1 SixGap16CertRow8.2), normGapLP (compLP SixGap16CertRow9.1 SixGap16CertRow9.2), normGapLP (compLP SixGap16CertRow10.1 SixGap16CertRow10.2), normGapLP (compLP SixGap16CertRow11.1 SixGap16CertRow11.2)]
  rw [SixGap16CompRow0, SixGap16CompRow1, SixGap16CompRow2, SixGap16CompRow3, SixGap16CompRow4, SixGap16CompRow5, SixGap16CompRow6, SixGap16CompRow7, SixGap16CompRow8, SixGap16CompRow9, SixGap16CompRow10, SixGap16CompRow11]
end Astra2.BenzenoidSix
end

section

namespace Astra2.BenzenoidSix
local instance BenzenoidSixDet16RootFactoredV1UPDec : DecidableEq UPoly := upDecEq
def SixDet16M (i k : Fin 11) : Entry :=
  match i.val, k.val with
  | 0, 0 => Entry.diag 2
  | 0, 1 => Entry.off (0, 0, 0, 0, 0, 0)
  | 0, 5 => Entry.off (0, 0, 0, 0, 0, 1)
  | 1, 0 => Entry.off (0, 0, 0, 0, 0, 0)
  | 1, 1 => Entry.diag 3
  | 1, 2 => Entry.off (0, 0, 0, 0, 0, 0)
  | 1, 4 => Entry.off (0, 0, 0, 1, 0, 0)
  | 1, 5 => Entry.off (0, 0, 0, 1, 0, 0)
  | 2, 1 => Entry.off (0, 0, 0, 0, 0, 0)
  | 2, 2 => Entry.diag 2
  | 2, 3 => Entry.off (0, 0, 0, 0, 0, 0)
  | 2, 4 => Entry.off (0, 0, 0, 0, 0, 0)
  | 3, 2 => Entry.off (0, 0, 0, 0, 0, 0)
  | 3, 3 => Entry.diag 2
  | 3, 4 => Entry.off (0, 0, 0, 0, 0, 0)
  | 3, 6 => Entry.off (0, 0, 0, 0, 0, 0)
  | 4, 1 => Entry.off (0, 0, 0, -1, 0, 0)
  | 4, 2 => Entry.off (0, 0, 0, 0, 0, 0)
  | 4, 3 => Entry.off (0, 0, 0, 0, 0, 0)
  | 4, 4 => Entry.diag 3
  | 4, 5 => Entry.off (0, 0, 0, 0, 0, 0)
  | 4, 6 => Entry.off (1, 0, 0, 0, 0, 0)
  | 4, 7 => Entry.off (1, 0, 0, 0, 0, 0)
  | 5, 0 => Entry.off (0, 0, 0, 0, 0, -1)
  | 5, 1 => Entry.off (0, 0, 0, -1, 0, 0)
  | 5, 4 => Entry.off (0, 0, 0, 0, 0, 0)
  | 5, 5 => Entry.diag 3
  | 5, 7 => Entry.off (0, 0, 0, 0, 1, 0)
  | 6, 3 => Entry.off (0, 0, 0, 0, 0, 0)
  | 6, 4 => Entry.off (-1, 0, 0, 0, 0, 0)
  | 6, 6 => Entry.diag 3
  | 6, 7 => Entry.off (0, 0, 0, 0, 0, 0)
  | 6, 8 => Entry.off (0, 0, 0, 0, 0, 0)
  | 7, 4 => Entry.off (-1, 0, 0, 0, 0, 0)
  | 7, 5 => Entry.off (0, 0, 0, 0, -1, 0)
  | 7, 6 => Entry.off (0, 0, 0, 0, 0, 0)
  | 7, 7 => Entry.diag 3
  | 7, 8 => Entry.off (0, 1, 0, 0, 0, 0)
  | 7, 10 => Entry.off (0, 1, 0, 0, 0, 0)
  | 8, 6 => Entry.off (0, 0, 0, 0, 0, 0)
  | 8, 7 => Entry.off (0, -1, 0, 0, 0, 0)
  | 8, 8 => Entry.diag 3
  | 8, 9 => Entry.off (0, 0, 0, 0, 0, 0)
  | 8, 10 => Entry.off (0, 0, 0, 0, 0, 0)
  | 9, 8 => Entry.off (0, 0, 0, 0, 0, 0)
  | 9, 9 => Entry.diag 2
  | 9, 10 => Entry.off (0, 0, -1, 0, 0, 0)
  | 10, 7 => Entry.off (0, -1, 0, 0, 0, 0)
  | 10, 8 => Entry.off (0, 0, 0, 0, 0, 0)
  | 10, 9 => Entry.off (0, 0, 1, 0, 0, 0)
  | 10, 10 => Entry.diag 2
  | _, _ => Entry.zero
def SixDet16UP : UPoly := SixGap16UP
def SixDet16S7_6_7_9_10Val : UPoly := [(1,[(-1,(0,0,0,0,0,0))]),(2,[(-7,(0,0,0,0,0,0)),(1,(0,1,0,0,0,0))]),(3,[(-14,(0,0,0,0,0,0)),(3,(0,1,0,0,0,0))]),(4,[(-7,(0,0,0,0,0,0)),(1,(0,1,0,0,0,0)),(1,(0,1,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S7_6_7_9_10 : detFuel 4 SixDet16M [6, 7, 9, 10] 7 = SixDet16S7_6_7_9_10Val := by
  all_goals decide +kernel

def SixDet16S7_6_8_9_10Val : UPoly := [(1,[(1,(0,0,0,0,0,0))]),(2,[(-1,(0,-1,0,0,0,0)),(7,(0,0,0,0,0,0))]),(3,[(-3,(0,-1,0,0,0,0)),(13,(0,0,0,0,0,0))]),(4,[(-1,(0,-1,-1,0,0,0)),(-1,(0,-1,0,0,0,0)),(1,(0,0,-1,0,0,0)),(5,(0,0,0,0,0,0)),(1,(0,0,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S7_6_8_9_10 : detFuel 4 SixDet16M [6, 8, 9, 10] 7 = SixDet16S7_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S7_7_8_9_10Val : UPoly := [(0,[(1,(0,0,0,0,0,0))]),(1,[(10,(0,0,0,0,0,0))]),(2,[(32,(0,0,0,0,0,0))]),(3,[(1,(0,0,-1,0,0,0)),(37,(0,0,0,0,0,0)),(1,(0,0,1,0,0,0))]),(4,[(2,(0,0,-1,0,0,0)),(11,(0,0,0,0,0,0)),(2,(0,0,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S7_7_8_9_10 : detFuel 4 SixDet16M [7, 8, 9, 10] 7 = SixDet16S7_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S6_0_4_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S6_0_4_8_9_10 : detFuel 5 SixDet16M [0, 4, 8, 9, 10] 6 = SixDet16S6_0_4_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S6_0_6_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S6_0_6_8_9_10 : detFuel 5 SixDet16M [0, 6, 8, 9, 10] 6 = SixDet16S6_0_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S6_0_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S6_0_7_8_9_10 : detFuel 5 SixDet16M [0, 7, 8, 9, 10] 6 = SixDet16S6_0_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S6_1_4_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S6_1_4_8_9_10 : detFuel 5 SixDet16M [1, 4, 8, 9, 10] 6 = SixDet16S6_1_4_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S6_1_6_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S6_1_6_8_9_10 : detFuel 5 SixDet16M [1, 6, 8, 9, 10] 6 = SixDet16S6_1_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S6_1_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S6_1_7_8_9_10 : detFuel 5 SixDet16M [1, 7, 8, 9, 10] 6 = SixDet16S6_1_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S6_3_4_8_9_10Val : UPoly := [(2,[(1,(1,0,0,0,0,0))]),(3,[(7,(1,0,0,0,0,0))]),(4,[(13,(1,0,0,0,0,0))]),(5,[(1,(1,0,-1,0,0,0)),(5,(1,0,0,0,0,0)),(1,(1,0,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S6_3_4_8_9_10 : detFuel 5 SixDet16M [3, 4, 8, 9, 10] 6 = SixDet16S6_3_4_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S6_3_5_8_9_10Val : UPoly := [(2,[(1,(0,0,0,0,1,0))]),(3,[(7,(0,0,0,0,1,0))]),(4,[(13,(0,0,0,0,1,0))]),(5,[(1,(0,0,-1,0,1,0)),(5,(0,0,0,0,1,0)),(1,(0,0,1,0,1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S6_3_5_8_9_10 : detFuel 5 SixDet16M [3, 5, 8, 9, 10] 6 = SixDet16S6_3_5_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S6_3_7_8_9_10Val : UPoly := [(1,[(1,(0,0,0,0,0,0))]),(2,[(10,(0,0,0,0,0,0))]),(3,[(32,(0,0,0,0,0,0))]),(4,[(1,(0,0,-1,0,0,0)),(37,(0,0,0,0,0,0)),(1,(0,0,1,0,0,0))]),(5,[(2,(0,0,-1,0,0,0)),(11,(0,0,0,0,0,0)),(2,(0,0,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S6_3_7_8_9_10 : detFuel 5 SixDet16M [3, 7, 8, 9, 10] 6 = SixDet16S6_3_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S6_4_5_8_9_10Val : UPoly := [(2,[(1,(1,0,0,0,1,0))]),(3,[(7,(1,0,0,0,1,0))]),(4,[(13,(1,0,0,0,1,0))]),(5,[(1,(1,0,-1,0,1,0)),(5,(1,0,0,0,1,0)),(1,(1,0,1,0,1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S6_4_5_8_9_10 : detFuel 5 SixDet16M [4, 5, 8, 9, 10] 6 = SixDet16S6_4_5_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S6_4_6_8_9_10Val : UPoly := [(1,[(-1,(1,0,0,0,0,0))]),(2,[(-9,(1,0,0,0,0,0))]),(3,[(-1,(1,-1,0,0,0,0)),(-26,(1,0,0,0,0,0))]),(4,[(-3,(1,-1,0,0,0,0)),(-1,(1,0,-1,0,0,0)),(-27,(1,0,0,0,0,0)),(-1,(1,0,1,0,0,0))]),(5,[(-1,(1,-1,-1,0,0,0)),(-1,(1,-1,0,0,0,0)),(-2,(1,0,-1,0,0,0)),(-7,(1,0,0,0,0,0)),(-2,(1,0,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S6_4_6_8_9_10 : detFuel 5 SixDet16M [4, 6, 8, 9, 10] 6 = SixDet16S6_4_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S6_4_7_8_9_10Val : UPoly := [(1,[(1,(1,0,0,0,0,0))]),(2,[(9,(1,0,0,0,0,0))]),(3,[(25,(1,0,0,0,0,0)),(1,(1,1,0,0,0,0))]),(4,[(1,(1,0,-1,0,0,0)),(24,(1,0,0,0,0,0)),(1,(1,0,1,0,0,0)),(3,(1,1,0,0,0,0))]),(5,[(1,(1,0,-1,0,0,0)),(6,(1,0,0,0,0,0)),(1,(1,0,1,0,0,0)),(1,(1,1,0,0,0,0)),(1,(1,1,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S6_4_7_8_9_10 : detFuel 5 SixDet16M [4, 7, 8, 9, 10] 6 = SixDet16S6_4_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S6_5_6_8_9_10Val : UPoly := [(1,[(-1,(0,0,0,0,1,0))]),(2,[(-10,(0,0,0,0,1,0))]),(3,[(-33,(0,0,0,0,1,0))]),(4,[(-1,(0,0,-1,0,1,0)),(-40,(0,0,0,0,1,0)),(-1,(0,0,1,0,1,0))]),(5,[(-3,(0,0,-1,0,1,0)),(-12,(0,0,0,0,1,0)),(-3,(0,0,1,0,1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S6_5_6_8_9_10 : detFuel 5 SixDet16M [5, 6, 8, 9, 10] 6 = SixDet16S6_5_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S6_5_7_8_9_10Val : UPoly := [(2,[(-1,(0,0,0,0,1,0))]),(3,[(-7,(0,0,0,0,1,0)),(1,(0,1,0,0,1,0))]),(4,[(-13,(0,0,0,0,1,0)),(3,(0,1,0,0,1,0))]),(5,[(-1,(0,0,-1,0,1,0)),(-5,(0,0,0,0,1,0)),(-1,(0,0,1,0,1,0)),(1,(0,1,0,0,1,0)),(1,(0,1,1,0,1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S6_5_7_8_9_10 : detFuel 5 SixDet16M [5, 7, 8, 9, 10] 6 = SixDet16S6_5_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S6_6_7_8_9_10Val : UPoly := [(0,[(1,(0,0,0,0,0,0))]),(1,[(13,(0,0,0,0,0,0))]),(2,[(60,(0,0,0,0,0,0))]),(3,[(1,(0,-1,0,0,0,0)),(1,(0,0,-1,0,0,0)),(119,(0,0,0,0,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,0))]),(4,[(3,(0,-1,0,0,0,0)),(5,(0,0,-1,0,0,0)),(95,(0,0,0,0,0,0)),(5,(0,0,1,0,0,0)),(3,(0,1,0,0,0,0))]),(5,[(1,(0,-1,-1,0,0,0)),(1,(0,-1,0,0,0,0)),(5,(0,0,-1,0,0,0)),(21,(0,0,0,0,0,0)),(5,(0,0,1,0,0,0)),(1,(0,1,0,0,0,0)),(1,(0,1,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S6_6_7_8_9_10 : detFuel 5 SixDet16M [6, 7, 8, 9, 10] 6 = SixDet16S6_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.diag 3) (detFuel 4 SixDet16M [7, 8, 9, 10] 7)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 4 SixDet16M [6, 8, 9, 10] 7))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 4 SixDet16M [6, 7, 9, 10] 7)) ([]))) = SixDet16S6_6_7_8_9_10Val
  rw [SixDet16S7_7_8_9_10, SixDet16S7_6_8_9_10, SixDet16S7_6_7_9_10]
  all_goals decide +kernel

def SixDet16S5_0_1_3_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_0_1_3_8_9_10 : detFuel 6 SixDet16M [0, 1, 3, 8, 9, 10] 5 = SixDet16S5_0_1_3_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S5_0_1_4_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_0_1_4_8_9_10 : detFuel 6 SixDet16M [0, 1, 4, 8, 9, 10] 5 = SixDet16S5_0_1_4_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S5_0_1_6_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_0_1_6_8_9_10 : detFuel 6 SixDet16M [0, 1, 6, 8, 9, 10] 5 = SixDet16S5_0_1_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S5_0_1_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_0_1_7_8_9_10 : detFuel 6 SixDet16M [0, 1, 7, 8, 9, 10] 5 = SixDet16S5_0_1_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S5_0_2_3_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_0_2_3_8_9_10 : detFuel 6 SixDet16M [0, 2, 3, 8, 9, 10] 5 = SixDet16S5_0_2_3_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S5_0_2_4_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_0_2_4_8_9_10 : detFuel 6 SixDet16M [0, 2, 4, 8, 9, 10] 5 = SixDet16S5_0_2_4_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S5_0_2_5_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_0_2_5_8_9_10 : detFuel 6 SixDet16M [0, 2, 5, 8, 9, 10] 5 = SixDet16S5_0_2_5_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S5_0_2_6_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_0_2_6_8_9_10 : detFuel 6 SixDet16M [0, 2, 6, 8, 9, 10] 5 = SixDet16S5_0_2_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S5_0_2_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_0_2_7_8_9_10 : detFuel 6 SixDet16M [0, 2, 7, 8, 9, 10] 5 = SixDet16S5_0_2_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S5_0_3_4_8_9_10Val : UPoly := [(3,[(1,(1,0,0,0,0,1))]),(4,[(7,(1,0,0,0,0,1))]),(5,[(13,(1,0,0,0,0,1))]),(6,[(1,(1,0,-1,0,0,1)),(5,(1,0,0,0,0,1)),(1,(1,0,1,0,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_0_3_4_8_9_10 : detFuel 6 SixDet16M [0, 3, 4, 8, 9, 10] 5 = SixDet16S5_0_3_4_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S5_0_3_5_8_9_10Val : UPoly := [(3,[(1,(0,0,0,0,1,1))]),(4,[(7,(0,0,0,0,1,1))]),(5,[(13,(0,0,0,0,1,1))]),(6,[(1,(0,0,-1,0,1,1)),(5,(0,0,0,0,1,1)),(1,(0,0,1,0,1,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_0_3_5_8_9_10 : detFuel 6 SixDet16M [0, 3, 5, 8, 9, 10] 5 = SixDet16S5_0_3_5_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S5_0_3_6_8_9_10Val : UPoly := [(3,[(1,(0,0,0,0,0,1))]),(4,[(-1,(0,-1,0,0,0,1)),(7,(0,0,0,0,0,1))]),(5,[(-3,(0,-1,0,0,0,1)),(13,(0,0,0,0,0,1))]),(6,[(-1,(0,-1,-1,0,0,1)),(-1,(0,-1,0,0,0,1)),(1,(0,0,-1,0,0,1)),(5,(0,0,0,0,0,1)),(1,(0,0,1,0,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_0_3_6_8_9_10 : detFuel 6 SixDet16M [0, 3, 6, 8, 9, 10] 5 = SixDet16S5_0_3_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S5_0_3_7_8_9_10Val : UPoly := [(2,[(1,(0,0,0,0,0,1))]),(3,[(10,(0,0,0,0,0,1))]),(4,[(32,(0,0,0,0,0,1))]),(5,[(1,(0,0,-1,0,0,1)),(37,(0,0,0,0,0,1)),(1,(0,0,1,0,0,1))]),(6,[(2,(0,0,-1,0,0,1)),(11,(0,0,0,0,0,1)),(2,(0,0,1,0,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_0_3_7_8_9_10 : detFuel 6 SixDet16M [0, 3, 7, 8, 9, 10] 5 = SixDet16S5_0_3_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S5_0_4_5_8_9_10Val : UPoly := [(3,[(1,(1,0,0,0,1,1))]),(4,[(7,(1,0,0,0,1,1))]),(5,[(13,(1,0,0,0,1,1))]),(6,[(1,(1,0,-1,0,1,1)),(5,(1,0,0,0,1,1)),(1,(1,0,1,0,1,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_0_4_5_8_9_10 : detFuel 6 SixDet16M [0, 4, 5, 8, 9, 10] 5 = SixDet16S5_0_4_5_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S5_0_4_6_8_9_10Val : UPoly := [(2,[(-1,(1,0,0,0,0,1))]),(3,[(-9,(1,0,0,0,0,1))]),(4,[(-1,(1,-1,0,0,0,1)),(-26,(1,0,0,0,0,1))]),(5,[(-3,(1,-1,0,0,0,1)),(-1,(1,0,-1,0,0,1)),(-27,(1,0,0,0,0,1)),(-1,(1,0,1,0,0,1))]),(6,[(-1,(1,-1,-1,0,0,1)),(-1,(1,-1,0,0,0,1)),(-2,(1,0,-1,0,0,1)),(-7,(1,0,0,0,0,1)),(-2,(1,0,1,0,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_0_4_6_8_9_10 : detFuel 6 SixDet16M [0, 4, 6, 8, 9, 10] 5 = SixDet16S5_0_4_6_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 1)) (detFuel 5 SixDet16M [4, 6, 8, 9, 10] 6)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet16M [0, 6, 8, 9, 10] 6))) ([])) = SixDet16S5_0_4_6_8_9_10Val
  rw [SixDet16S6_4_6_8_9_10, SixDet16S6_0_6_8_9_10]
  all_goals decide +kernel

def SixDet16S5_0_4_7_8_9_10Val : UPoly := [(2,[(1,(1,0,0,0,0,1))]),(3,[(9,(1,0,0,0,0,1))]),(4,[(25,(1,0,0,0,0,1)),(1,(1,1,0,0,0,1))]),(5,[(1,(1,0,-1,0,0,1)),(24,(1,0,0,0,0,1)),(1,(1,0,1,0,0,1)),(3,(1,1,0,0,0,1))]),(6,[(1,(1,0,-1,0,0,1)),(6,(1,0,0,0,0,1)),(1,(1,0,1,0,0,1)),(1,(1,1,0,0,0,1)),(1,(1,1,1,0,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_0_4_7_8_9_10 : detFuel 6 SixDet16M [0, 4, 7, 8, 9, 10] 5 = SixDet16S5_0_4_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 1)) (detFuel 5 SixDet16M [4, 7, 8, 9, 10] 6)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet16M [0, 7, 8, 9, 10] 6))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 5 SixDet16M [0, 4, 8, 9, 10] 6)) ([]))) = SixDet16S5_0_4_7_8_9_10Val
  rw [SixDet16S6_4_7_8_9_10, SixDet16S6_0_7_8_9_10, SixDet16S6_0_4_8_9_10]
  all_goals decide +kernel

def SixDet16S5_0_5_6_8_9_10Val : UPoly := [(2,[(-1,(0,0,0,0,1,1))]),(3,[(-10,(0,0,0,0,1,1))]),(4,[(-33,(0,0,0,0,1,1))]),(5,[(-1,(0,0,-1,0,1,1)),(-40,(0,0,0,0,1,1)),(-1,(0,0,1,0,1,1))]),(6,[(-3,(0,0,-1,0,1,1)),(-12,(0,0,0,0,1,1)),(-3,(0,0,1,0,1,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_0_5_6_8_9_10 : detFuel 6 SixDet16M [0, 5, 6, 8, 9, 10] 5 = SixDet16S5_0_5_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S5_0_5_7_8_9_10Val : UPoly := [(3,[(-1,(0,0,0,0,1,1))]),(4,[(-7,(0,0,0,0,1,1)),(1,(0,1,0,0,1,1))]),(5,[(-13,(0,0,0,0,1,1)),(3,(0,1,0,0,1,1))]),(6,[(-1,(0,0,-1,0,1,1)),(-5,(0,0,0,0,1,1)),(-1,(0,0,1,0,1,1)),(1,(0,1,0,0,1,1)),(1,(0,1,1,0,1,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_0_5_7_8_9_10 : detFuel 6 SixDet16M [0, 5, 7, 8, 9, 10] 5 = SixDet16S5_0_5_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S5_0_6_7_8_9_10Val : UPoly := [(1,[(1,(0,0,0,0,0,1))]),(2,[(13,(0,0,0,0,0,1))]),(3,[(60,(0,0,0,0,0,1))]),(4,[(1,(0,-1,0,0,0,1)),(1,(0,0,-1,0,0,1)),(119,(0,0,0,0,0,1)),(1,(0,0,1,0,0,1)),(1,(0,1,0,0,0,1))]),(5,[(3,(0,-1,0,0,0,1)),(5,(0,0,-1,0,0,1)),(95,(0,0,0,0,0,1)),(5,(0,0,1,0,0,1)),(3,(0,1,0,0,0,1))]),(6,[(1,(0,-1,-1,0,0,1)),(1,(0,-1,0,0,0,1)),(5,(0,0,-1,0,0,1)),(21,(0,0,0,0,0,1)),(5,(0,0,1,0,0,1)),(1,(0,1,0,0,0,1)),(1,(0,1,1,0,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_0_6_7_8_9_10 : detFuel 6 SixDet16M [0, 6, 7, 8, 9, 10] 5 = SixDet16S5_0_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 1)) (detFuel 5 SixDet16M [6, 7, 8, 9, 10] 6)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 5 SixDet16M [0, 6, 8, 9, 10] 6)) ([])) = SixDet16S5_0_6_7_8_9_10Val
  rw [SixDet16S6_6_7_8_9_10, SixDet16S6_0_6_8_9_10]
  all_goals decide +kernel

def SixDet16S5_1_2_3_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_1_2_3_8_9_10 : detFuel 6 SixDet16M [1, 2, 3, 8, 9, 10] 5 = SixDet16S5_1_2_3_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S5_1_2_4_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_1_2_4_8_9_10 : detFuel 6 SixDet16M [1, 2, 4, 8, 9, 10] 5 = SixDet16S5_1_2_4_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S5_1_2_5_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_1_2_5_8_9_10 : detFuel 6 SixDet16M [1, 2, 5, 8, 9, 10] 5 = SixDet16S5_1_2_5_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S5_1_2_6_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_1_2_6_8_9_10 : detFuel 6 SixDet16M [1, 2, 6, 8, 9, 10] 5 = SixDet16S5_1_2_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S5_1_2_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_1_2_7_8_9_10 : detFuel 6 SixDet16M [1, 2, 7, 8, 9, 10] 5 = SixDet16S5_1_2_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S5_1_3_4_8_9_10Val : UPoly := [(3,[(1,(1,0,0,1,0,0))]),(4,[(7,(1,0,0,1,0,0))]),(5,[(13,(1,0,0,1,0,0))]),(6,[(1,(1,0,-1,1,0,0)),(5,(1,0,0,1,0,0)),(1,(1,0,1,1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_1_3_4_8_9_10 : detFuel 6 SixDet16M [1, 3, 4, 8, 9, 10] 5 = SixDet16S5_1_3_4_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S5_1_3_5_8_9_10Val : UPoly := [(3,[(1,(0,0,0,1,1,0))]),(4,[(7,(0,0,0,1,1,0))]),(5,[(13,(0,0,0,1,1,0))]),(6,[(1,(0,0,-1,1,1,0)),(5,(0,0,0,1,1,0)),(1,(0,0,1,1,1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_1_3_5_8_9_10 : detFuel 6 SixDet16M [1, 3, 5, 8, 9, 10] 5 = SixDet16S5_1_3_5_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S5_1_3_6_8_9_10Val : UPoly := [(3,[(1,(0,0,0,1,0,0))]),(4,[(-1,(0,-1,0,1,0,0)),(7,(0,0,0,1,0,0))]),(5,[(-3,(0,-1,0,1,0,0)),(13,(0,0,0,1,0,0))]),(6,[(-1,(0,-1,-1,1,0,0)),(-1,(0,-1,0,1,0,0)),(1,(0,0,-1,1,0,0)),(5,(0,0,0,1,0,0)),(1,(0,0,1,1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_1_3_6_8_9_10 : detFuel 6 SixDet16M [1, 3, 6, 8, 9, 10] 5 = SixDet16S5_1_3_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S5_1_3_7_8_9_10Val : UPoly := [(2,[(1,(0,0,0,1,0,0))]),(3,[(10,(0,0,0,1,0,0))]),(4,[(32,(0,0,0,1,0,0))]),(5,[(1,(0,0,-1,1,0,0)),(37,(0,0,0,1,0,0)),(1,(0,0,1,1,0,0))]),(6,[(2,(0,0,-1,1,0,0)),(11,(0,0,0,1,0,0)),(2,(0,0,1,1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_1_3_7_8_9_10 : detFuel 6 SixDet16M [1, 3, 7, 8, 9, 10] 5 = SixDet16S5_1_3_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S5_1_4_5_8_9_10Val : UPoly := [(3,[(1,(1,0,0,1,1,0))]),(4,[(7,(1,0,0,1,1,0))]),(5,[(13,(1,0,0,1,1,0))]),(6,[(1,(1,0,-1,1,1,0)),(5,(1,0,0,1,1,0)),(1,(1,0,1,1,1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_1_4_5_8_9_10 : detFuel 6 SixDet16M [1, 4, 5, 8, 9, 10] 5 = SixDet16S5_1_4_5_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S5_1_4_6_8_9_10Val : UPoly := [(2,[(-1,(1,0,0,1,0,0))]),(3,[(-9,(1,0,0,1,0,0))]),(4,[(-1,(1,-1,0,1,0,0)),(-26,(1,0,0,1,0,0))]),(5,[(-3,(1,-1,0,1,0,0)),(-1,(1,0,-1,1,0,0)),(-27,(1,0,0,1,0,0)),(-1,(1,0,1,1,0,0))]),(6,[(-1,(1,-1,-1,1,0,0)),(-1,(1,-1,0,1,0,0)),(-2,(1,0,-1,1,0,0)),(-7,(1,0,0,1,0,0)),(-2,(1,0,1,1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_1_4_6_8_9_10 : detFuel 6 SixDet16M [1, 4, 6, 8, 9, 10] 5 = SixDet16S5_1_4_6_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 5 SixDet16M [4, 6, 8, 9, 10] 6)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet16M [1, 6, 8, 9, 10] 6))) ([])) = SixDet16S5_1_4_6_8_9_10Val
  rw [SixDet16S6_4_6_8_9_10, SixDet16S6_1_6_8_9_10]
  all_goals decide +kernel

def SixDet16S5_1_4_7_8_9_10Val : UPoly := [(2,[(1,(1,0,0,1,0,0))]),(3,[(9,(1,0,0,1,0,0))]),(4,[(25,(1,0,0,1,0,0)),(1,(1,1,0,1,0,0))]),(5,[(1,(1,0,-1,1,0,0)),(24,(1,0,0,1,0,0)),(1,(1,0,1,1,0,0)),(3,(1,1,0,1,0,0))]),(6,[(1,(1,0,-1,1,0,0)),(6,(1,0,0,1,0,0)),(1,(1,0,1,1,0,0)),(1,(1,1,0,1,0,0)),(1,(1,1,1,1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_1_4_7_8_9_10 : detFuel 6 SixDet16M [1, 4, 7, 8, 9, 10] 5 = SixDet16S5_1_4_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 5 SixDet16M [4, 7, 8, 9, 10] 6)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet16M [1, 7, 8, 9, 10] 6))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 5 SixDet16M [1, 4, 8, 9, 10] 6)) ([]))) = SixDet16S5_1_4_7_8_9_10Val
  rw [SixDet16S6_4_7_8_9_10, SixDet16S6_1_7_8_9_10, SixDet16S6_1_4_8_9_10]
  all_goals decide +kernel

def SixDet16S5_1_5_6_8_9_10Val : UPoly := [(2,[(-1,(0,0,0,1,1,0))]),(3,[(-10,(0,0,0,1,1,0))]),(4,[(-33,(0,0,0,1,1,0))]),(5,[(-1,(0,0,-1,1,1,0)),(-40,(0,0,0,1,1,0)),(-1,(0,0,1,1,1,0))]),(6,[(-3,(0,0,-1,1,1,0)),(-12,(0,0,0,1,1,0)),(-3,(0,0,1,1,1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_1_5_6_8_9_10 : detFuel 6 SixDet16M [1, 5, 6, 8, 9, 10] 5 = SixDet16S5_1_5_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S5_1_5_7_8_9_10Val : UPoly := [(3,[(-1,(0,0,0,1,1,0))]),(4,[(-7,(0,0,0,1,1,0)),(1,(0,1,0,1,1,0))]),(5,[(-13,(0,0,0,1,1,0)),(3,(0,1,0,1,1,0))]),(6,[(-1,(0,0,-1,1,1,0)),(-5,(0,0,0,1,1,0)),(-1,(0,0,1,1,1,0)),(1,(0,1,0,1,1,0)),(1,(0,1,1,1,1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_1_5_7_8_9_10 : detFuel 6 SixDet16M [1, 5, 7, 8, 9, 10] 5 = SixDet16S5_1_5_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S5_1_6_7_8_9_10Val : UPoly := [(1,[(1,(0,0,0,1,0,0))]),(2,[(13,(0,0,0,1,0,0))]),(3,[(60,(0,0,0,1,0,0))]),(4,[(1,(0,-1,0,1,0,0)),(1,(0,0,-1,1,0,0)),(119,(0,0,0,1,0,0)),(1,(0,0,1,1,0,0)),(1,(0,1,0,1,0,0))]),(5,[(3,(0,-1,0,1,0,0)),(5,(0,0,-1,1,0,0)),(95,(0,0,0,1,0,0)),(5,(0,0,1,1,0,0)),(3,(0,1,0,1,0,0))]),(6,[(1,(0,-1,-1,1,0,0)),(1,(0,-1,0,1,0,0)),(5,(0,0,-1,1,0,0)),(21,(0,0,0,1,0,0)),(5,(0,0,1,1,0,0)),(1,(0,1,0,1,0,0)),(1,(0,1,1,1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_1_6_7_8_9_10 : detFuel 6 SixDet16M [1, 6, 7, 8, 9, 10] 5 = SixDet16S5_1_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 5 SixDet16M [6, 7, 8, 9, 10] 6)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 5 SixDet16M [1, 6, 8, 9, 10] 6)) ([])) = SixDet16S5_1_6_7_8_9_10Val
  rw [SixDet16S6_6_7_8_9_10, SixDet16S6_1_6_8_9_10]
  all_goals decide +kernel

def SixDet16S5_2_3_4_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_2_3_4_8_9_10 : detFuel 6 SixDet16M [2, 3, 4, 8, 9, 10] 5 = SixDet16S5_2_3_4_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S5_2_3_5_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_2_3_5_8_9_10 : detFuel 6 SixDet16M [2, 3, 5, 8, 9, 10] 5 = SixDet16S5_2_3_5_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S5_2_3_6_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_2_3_6_8_9_10 : detFuel 6 SixDet16M [2, 3, 6, 8, 9, 10] 5 = SixDet16S5_2_3_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S5_2_3_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_2_3_7_8_9_10 : detFuel 6 SixDet16M [2, 3, 7, 8, 9, 10] 5 = SixDet16S5_2_3_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S5_2_4_5_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_2_4_5_8_9_10 : detFuel 6 SixDet16M [2, 4, 5, 8, 9, 10] 5 = SixDet16S5_2_4_5_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S5_2_4_6_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_2_4_6_8_9_10 : detFuel 6 SixDet16M [2, 4, 6, 8, 9, 10] 5 = SixDet16S5_2_4_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S5_2_4_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_2_4_7_8_9_10 : detFuel 6 SixDet16M [2, 4, 7, 8, 9, 10] 5 = SixDet16S5_2_4_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S5_2_5_6_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_2_5_6_8_9_10 : detFuel 6 SixDet16M [2, 5, 6, 8, 9, 10] 5 = SixDet16S5_2_5_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S5_2_5_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_2_5_7_8_9_10 : detFuel 6 SixDet16M [2, 5, 7, 8, 9, 10] 5 = SixDet16S5_2_5_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S5_2_6_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_2_6_7_8_9_10 : detFuel 6 SixDet16M [2, 6, 7, 8, 9, 10] 5 = SixDet16S5_2_6_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S5_3_4_5_8_9_10Val : UPoly := [(2,[(1,(1,0,0,0,0,0))]),(3,[(-1,(0,0,0,0,1,0)),(10,(1,0,0,0,0,0))]),(4,[(-7,(0,0,0,0,1,0)),(34,(1,0,0,0,0,0))]),(5,[(-13,(0,0,0,0,1,0)),(1,(1,0,-1,0,0,0)),(44,(1,0,0,0,0,0)),(1,(1,0,1,0,0,0))]),(6,[(-1,(0,0,-1,0,1,0)),(-5,(0,0,0,0,1,0)),(-1,(0,0,1,0,1,0)),(3,(1,0,-1,0,0,0)),(15,(1,0,0,0,0,0)),(3,(1,0,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_3_4_5_8_9_10 : detFuel 6 SixDet16M [3, 4, 5, 8, 9, 10] 5 = SixDet16S5_3_4_5_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S5_3_4_6_8_9_10Val : UPoly := [(3,[(-1,(0,0,0,0,0,0))]),(4,[(1,(0,-1,0,0,0,0)),(-7,(0,0,0,0,0,0))]),(5,[(3,(0,-1,0,0,0,0)),(-13,(0,0,0,0,0,0))]),(6,[(1,(0,-1,-1,0,0,0)),(1,(0,-1,0,0,0,0)),(-1,(0,0,-1,0,0,0)),(-5,(0,0,0,0,0,0)),(-1,(0,0,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_3_4_6_8_9_10 : detFuel 6 SixDet16M [3, 4, 6, 8, 9, 10] 5 = SixDet16S5_3_4_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S5_3_4_7_8_9_10Val : UPoly := [(2,[(-1,(0,0,0,0,0,0))]),(3,[(-10,(0,0,0,0,0,0)),(1,(1,0,0,0,-1,0))]),(4,[(-32,(0,0,0,0,0,0)),(7,(1,0,0,0,-1,0))]),(5,[(-1,(0,0,-1,0,0,0)),(-37,(0,0,0,0,0,0)),(-1,(0,0,1,0,0,0)),(13,(1,0,0,0,-1,0))]),(6,[(-2,(0,0,-1,0,0,0)),(-11,(0,0,0,0,0,0)),(-2,(0,0,1,0,0,0)),(1,(1,0,-1,0,-1,0)),(5,(1,0,0,0,-1,0)),(1,(1,0,1,0,-1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_3_4_7_8_9_10 : detFuel 6 SixDet16M [3, 4, 7, 8, 9, 10] 5 = SixDet16S5_3_4_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet16M [3, 7, 8, 9, 10] 6))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 5 SixDet16M [3, 4, 8, 9, 10] 6)) ([])) = SixDet16S5_3_4_7_8_9_10Val
  rw [SixDet16S6_3_7_8_9_10, SixDet16S6_3_4_8_9_10]
  all_goals decide +kernel

def SixDet16S5_3_5_6_8_9_10Val : UPoly := [(2,[(-1,(0,0,0,0,0,0))]),(3,[(1,(0,-1,0,0,0,0)),(-10,(0,0,0,0,0,0))]),(4,[(6,(0,-1,0,0,0,0)),(-34,(0,0,0,0,0,0))]),(5,[(1,(0,-1,-1,0,0,0)),(10,(0,-1,0,0,0,0)),(-1,(0,0,-1,0,0,0)),(-44,(0,0,0,0,0,0)),(-1,(0,0,1,0,0,0))]),(6,[(3,(0,-1,-1,0,0,0)),(3,(0,-1,0,0,0,0)),(-3,(0,0,-1,0,0,0)),(-15,(0,0,0,0,0,0)),(-3,(0,0,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_3_5_6_8_9_10 : detFuel 6 SixDet16M [3, 5, 6, 8, 9, 10] 5 = SixDet16S5_3_5_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S5_3_5_7_8_9_10Val : UPoly := [(1,[(-1,(0,0,0,0,0,0))]),(2,[(-13,(0,0,0,0,0,0))]),(3,[(-61,(0,0,0,0,0,0))]),(4,[(-1,(0,0,-1,0,0,0)),(-126,(0,0,0,0,0,0)),(-1,(0,0,1,0,0,0))]),(5,[(-5,(0,0,-1,0,0,0)),(-109,(0,0,0,0,0,0)),(-5,(0,0,1,0,0,0))]),(6,[(-5,(0,0,-1,0,0,0)),(-28,(0,0,0,0,0,0)),(-5,(0,0,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_3_5_7_8_9_10 : detFuel 6 SixDet16M [3, 5, 7, 8, 9, 10] 5 = SixDet16S5_3_5_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 3) (detFuel 5 SixDet16M [3, 7, 8, 9, 10] 6))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 5 SixDet16M [3, 5, 8, 9, 10] 6)) ([])) = SixDet16S5_3_5_7_8_9_10Val
  rw [SixDet16S6_3_7_8_9_10, SixDet16S6_3_5_8_9_10]
  all_goals decide +kernel

def SixDet16S5_3_6_7_8_9_10Val : UPoly := [(3,[(1,(0,0,0,0,-1,0))]),(4,[(-1,(0,-1,0,0,-1,0)),(7,(0,0,0,0,-1,0))]),(5,[(-3,(0,-1,0,0,-1,0)),(13,(0,0,0,0,-1,0))]),(6,[(-1,(0,-1,-1,0,-1,0)),(-1,(0,-1,0,0,-1,0)),(1,(0,0,-1,0,-1,0)),(5,(0,0,0,0,-1,0)),(1,(0,0,1,0,-1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_3_6_7_8_9_10 : detFuel 6 SixDet16M [3, 6, 7, 8, 9, 10] 5 = SixDet16S5_3_6_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S5_4_5_6_8_9_10Val : UPoly := [(1,[(1,(1,0,0,0,0,0))]),(2,[(-1,(0,0,0,0,1,0)),(12,(1,0,0,0,0,0))]),(3,[(-10,(0,0,0,0,1,0)),(1,(1,-1,0,0,0,0)),(53,(1,0,0,0,0,0))]),(4,[(-33,(0,0,0,0,1,0)),(6,(1,-1,0,0,0,0)),(1,(1,0,-1,0,0,0)),(105,(1,0,0,0,0,0)),(1,(1,0,1,0,0,0))]),(5,[(-1,(0,0,-1,0,1,0)),(-40,(0,0,0,0,1,0)),(-1,(0,0,1,0,1,0)),(1,(1,-1,-1,0,0,0)),(10,(1,-1,0,0,0,0)),(5,(1,0,-1,0,0,0)),(88,(1,0,0,0,0,0)),(5,(1,0,1,0,0,0))]),(6,[(-3,(0,0,-1,0,1,0)),(-12,(0,0,0,0,1,0)),(-3,(0,0,1,0,1,0)),(3,(1,-1,-1,0,0,0)),(3,(1,-1,0,0,0,0)),(6,(1,0,-1,0,0,0)),(21,(1,0,0,0,0,0)),(6,(1,0,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_4_5_6_8_9_10 : detFuel 6 SixDet16M [4, 5, 6, 8, 9, 10] 5 = SixDet16S5_4_5_6_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet16M [5, 6, 8, 9, 10] 6)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 5 SixDet16M [4, 6, 8, 9, 10] 6))) ([])) = SixDet16S5_4_5_6_8_9_10Val
  rw [SixDet16S6_5_6_8_9_10, SixDet16S6_4_6_8_9_10]
  all_goals decide +kernel

def SixDet16S5_4_5_7_8_9_10Val : UPoly := [(1,[(-1,(1,0,0,0,0,0))]),(2,[(-12,(1,0,0,0,0,0))]),(3,[(-1,(0,0,0,0,1,0)),(-51,(1,0,0,0,0,0)),(-1,(1,1,0,0,0,0))]),(4,[(-7,(0,0,0,0,1,0)),(1,(0,1,0,0,1,0)),(-1,(1,0,-1,0,0,0)),(-92,(1,0,0,0,0,0)),(-1,(1,0,1,0,0,0)),(-6,(1,1,0,0,0,0))]),(5,[(-13,(0,0,0,0,1,0)),(3,(0,1,0,0,1,0)),(-4,(1,0,-1,0,0,0)),(-65,(1,0,0,0,0,0)),(-4,(1,0,1,0,0,0)),(-10,(1,1,0,0,0,0)),(-1,(1,1,1,0,0,0))]),(6,[(-1,(0,0,-1,0,1,0)),(-5,(0,0,0,0,1,0)),(-1,(0,0,1,0,1,0)),(1,(0,1,0,0,1,0)),(1,(0,1,1,0,1,0)),(-2,(1,0,-1,0,0,0)),(-13,(1,0,0,0,0,0)),(-2,(1,0,1,0,0,0)),(-3,(1,1,0,0,0,0)),(-3,(1,1,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_4_5_7_8_9_10 : detFuel 6 SixDet16M [4, 5, 7, 8, 9, 10] 5 = SixDet16S5_4_5_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet16M [5, 7, 8, 9, 10] 6)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 5 SixDet16M [4, 7, 8, 9, 10] 6))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 5 SixDet16M [4, 5, 8, 9, 10] 6)) ([]))) = SixDet16S5_4_5_7_8_9_10Val
  rw [SixDet16S6_5_7_8_9_10, SixDet16S6_4_7_8_9_10, SixDet16S6_4_5_8_9_10]
  all_goals decide +kernel

def typedRow311 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow312 : LPoly := [(13,(0,0,0,0,0,0)),(-1,(1,0,0,0,-1,0))]
def typedRow313 : LPoly := [(60,(0,0,0,0,0,0)),(-9,(1,0,0,0,-1,0))]
def typedRow314 : LPoly := [(1,(0,-1,0,0,0,0)),(1,(0,0,-1,0,0,0)),(119,(0,0,0,0,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,0)),(-1,(1,-1,0,0,-1,0)),(-26,(1,0,0,0,-1,0))]
def typedRow315 : LPoly := [(3,(0,-1,0,0,0,0)),(5,(0,0,-1,0,0,0)),(95,(0,0,0,0,0,0)),(5,(0,0,1,0,0,0)),(3,(0,1,0,0,0,0)),(-3,(1,-1,0,0,-1,0)),(-1,(1,0,-1,0,-1,0)),(-27,(1,0,0,0,-1,0)),(-1,(1,0,1,0,-1,0))]
def typedRow316 : LPoly := [(1,(0,-1,-1,0,0,0)),(1,(0,-1,0,0,0,0)),(5,(0,0,-1,0,0,0)),(21,(0,0,0,0,0,0)),(5,(0,0,1,0,0,0)),(1,(0,1,0,0,0,0)),(1,(0,1,1,0,0,0)),(-1,(1,-1,-1,0,-1,0)),(-1,(1,-1,0,0,-1,0)),(-2,(1,0,-1,0,-1,0)),(-7,(1,0,0,0,-1,0)),(-2,(1,0,1,0,-1,0))]
def SixDet16S5_4_6_7_8_9_10Val : UPoly := [(1,typedRow311),(2,typedRow312),(3,typedRow313),(4,typedRow314),(5,typedRow315),(6,typedRow316)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_4_6_7_8_9_10 : detFuel 6 SixDet16M [4, 6, 7, 8, 9, 10] 5 = SixDet16S5_4_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet16M [6, 7, 8, 9, 10] 6)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 5 SixDet16M [4, 6, 8, 9, 10] 6)) ([])) = SixDet16S5_4_6_7_8_9_10Val
  rw [SixDet16S6_6_7_8_9_10, SixDet16S6_4_6_8_9_10]
  all_goals decide +kernel

def SixDet16S5_5_6_7_8_9_10Val : UPoly := [(0,[(1,(0,0,0,0,0,0))]),(1,[(16,(0,0,0,0,0,0))]),(2,[(98,(0,0,0,0,0,0))]),(3,[(1,(0,-1,0,0,0,0)),(1,(0,0,-1,0,0,0)),(289,(0,0,0,0,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,0))]),(4,[(6,(0,-1,0,0,0,0)),(8,(0,0,-1,0,0,0)),(419,(0,0,0,0,0,0)),(8,(0,0,1,0,0,0)),(6,(0,1,0,0,0,0))]),(5,[(1,(0,-1,-1,0,0,0)),(10,(0,-1,0,0,0,0)),(19,(0,0,-1,0,0,0)),(266,(0,0,0,0,0,0)),(19,(0,0,1,0,0,0)),(10,(0,1,0,0,0,0)),(1,(0,1,1,0,0,0))]),(6,[(3,(0,-1,-1,0,0,0)),(3,(0,-1,0,0,0,0)),(12,(0,0,-1,0,0,0)),(51,(0,0,0,0,0,0)),(12,(0,0,1,0,0,0)),(3,(0,1,0,0,0,0)),(3,(0,1,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S5_5_6_7_8_9_10 : detFuel 6 SixDet16M [5, 6, 7, 8, 9, 10] 5 = SixDet16S5_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.diag 3) (detFuel 5 SixDet16M [6, 7, 8, 9, 10] 6)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 5 SixDet16M [5, 6, 8, 9, 10] 6)) ([])) = SixDet16S5_5_6_7_8_9_10Val
  rw [SixDet16S6_6_7_8_9_10, SixDet16S6_5_6_8_9_10]
  all_goals decide +kernel

def SixDet16S4_0_1_2_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S4_0_1_2_7_8_9_10 : detFuel 7 SixDet16M [0, 1, 2, 7, 8, 9, 10] 4 = SixDet16S4_0_1_2_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet16S4_0_1_3_7_8_9_10Val : UPoly := [(3,[(-1,(0,0,0,1,0,1))]),(4,[(-10,(0,0,0,1,0,1))]),(5,[(-32,(0,0,0,1,0,1))]),(6,[(-1,(0,0,-1,1,0,1)),(-37,(0,0,0,1,0,1)),(-1,(0,0,1,1,0,1))]),(7,[(-2,(0,0,-1,1,0,1)),(-11,(0,0,0,1,0,1)),(-2,(0,0,1,1,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S4_0_1_3_7_8_9_10 : detFuel 7 SixDet16M [0, 1, 3, 7, 8, 9, 10] 4 = SixDet16S4_0_1_3_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet16M [0, 3, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [0, 1, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [0, 1, 3, 8, 9, 10] 5))) ([]))) = SixDet16S4_0_1_3_7_8_9_10Val
  rw [SixDet16S5_0_3_7_8_9_10, SixDet16S5_0_1_7_8_9_10, SixDet16S5_0_1_3_8_9_10]
  all_goals decide +kernel

def SixDet16S4_0_1_4_7_8_9_10Val : UPoly := [(3,[(-1,(1,0,0,1,0,1))]),(4,[(-9,(1,0,0,1,0,1))]),(5,[(-25,(1,0,0,1,0,1)),(-1,(1,1,0,1,0,1))]),(6,[(-1,(1,0,-1,1,0,1)),(-24,(1,0,0,1,0,1)),(-1,(1,0,1,1,0,1)),(-3,(1,1,0,1,0,1))]),(7,[(-1,(1,0,-1,1,0,1)),(-6,(1,0,0,1,0,1)),(-1,(1,0,1,1,0,1)),(-1,(1,1,0,1,0,1)),(-1,(1,1,1,1,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S4_0_1_4_7_8_9_10 : detFuel 7 SixDet16M [0, 1, 4, 7, 8, 9, 10] 4 = SixDet16S4_0_1_4_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet16M [0, 4, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet16M [0, 1, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [0, 1, 4, 8, 9, 10] 5))) ([]))) = SixDet16S4_0_1_4_7_8_9_10Val
  rw [SixDet16S5_0_4_7_8_9_10, SixDet16S5_0_1_7_8_9_10, SixDet16S5_0_1_4_8_9_10]
  all_goals decide +kernel

def SixDet16S4_0_1_6_7_8_9_10Val : UPoly := [(2,[(-1,(0,0,0,1,0,1))]),(3,[(-13,(0,0,0,1,0,1))]),(4,[(-60,(0,0,0,1,0,1))]),(5,[(-1,(0,-1,0,1,0,1)),(-1,(0,0,-1,1,0,1)),(-119,(0,0,0,1,0,1)),(-1,(0,0,1,1,0,1)),(-1,(0,1,0,1,0,1))]),(6,[(-3,(0,-1,0,1,0,1)),(-5,(0,0,-1,1,0,1)),(-95,(0,0,0,1,0,1)),(-5,(0,0,1,1,0,1)),(-3,(0,1,0,1,0,1))]),(7,[(-1,(0,-1,-1,1,0,1)),(-1,(0,-1,0,1,0,1)),(-5,(0,0,-1,1,0,1)),(-21,(0,0,0,1,0,1)),(-5,(0,0,1,1,0,1)),(-1,(0,1,0,1,0,1)),(-1,(0,1,1,1,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S4_0_1_6_7_8_9_10 : detFuel 7 SixDet16M [0, 1, 6, 7, 8, 9, 10] 4 = SixDet16S4_0_1_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet16M [0, 6, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [0, 1, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [0, 1, 6, 8, 9, 10] 5))) ([]))) = SixDet16S4_0_1_6_7_8_9_10Val
  rw [SixDet16S5_0_6_7_8_9_10, SixDet16S5_0_1_7_8_9_10, SixDet16S5_0_1_6_8_9_10]
  all_goals decide +kernel

def SixDet16S4_0_2_3_7_8_9_10Val : UPoly := [(3,[(-1,(0,0,0,0,0,1))]),(4,[(-10,(0,0,0,0,0,1))]),(5,[(-32,(0,0,0,0,0,1))]),(6,[(-1,(0,0,-1,0,0,1)),(-37,(0,0,0,0,0,1)),(-1,(0,0,1,0,0,1))]),(7,[(-2,(0,0,-1,0,0,1)),(-11,(0,0,0,0,0,1)),(-2,(0,0,1,0,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S4_0_2_3_7_8_9_10 : detFuel 7 SixDet16M [0, 2, 3, 7, 8, 9, 10] 4 = SixDet16S4_0_2_3_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [0, 3, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [0, 2, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [0, 2, 3, 8, 9, 10] 5))) ([]))) = SixDet16S4_0_2_3_7_8_9_10Val
  rw [SixDet16S5_0_3_7_8_9_10, SixDet16S5_0_2_7_8_9_10, SixDet16S5_0_2_3_8_9_10]
  all_goals decide +kernel

def SixDet16S4_0_2_4_7_8_9_10Val : UPoly := [(3,[(-1,(1,0,0,0,0,1))]),(4,[(-9,(1,0,0,0,0,1))]),(5,[(-25,(1,0,0,0,0,1)),(-1,(1,1,0,0,0,1))]),(6,[(-1,(1,0,-1,0,0,1)),(-24,(1,0,0,0,0,1)),(-1,(1,0,1,0,0,1)),(-3,(1,1,0,0,0,1))]),(7,[(-1,(1,0,-1,0,0,1)),(-6,(1,0,0,0,0,1)),(-1,(1,0,1,0,0,1)),(-1,(1,1,0,0,0,1)),(-1,(1,1,1,0,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S4_0_2_4_7_8_9_10 : detFuel 7 SixDet16M [0, 2, 4, 7, 8, 9, 10] 4 = SixDet16S4_0_2_4_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [0, 4, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet16M [0, 2, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [0, 2, 4, 8, 9, 10] 5))) ([]))) = SixDet16S4_0_2_4_7_8_9_10Val
  rw [SixDet16S5_0_4_7_8_9_10, SixDet16S5_0_2_7_8_9_10, SixDet16S5_0_2_4_8_9_10]
  all_goals decide +kernel

def SixDet16S4_0_2_5_7_8_9_10Val : UPoly := [(4,[(1,(0,0,0,0,1,1))]),(5,[(7,(0,0,0,0,1,1)),(-1,(0,1,0,0,1,1))]),(6,[(13,(0,0,0,0,1,1)),(-3,(0,1,0,0,1,1))]),(7,[(1,(0,0,-1,0,1,1)),(5,(0,0,0,0,1,1)),(1,(0,0,1,0,1,1)),(-1,(0,1,0,0,1,1)),(-1,(0,1,1,0,1,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S4_0_2_5_7_8_9_10 : detFuel 7 SixDet16M [0, 2, 5, 7, 8, 9, 10] 4 = SixDet16S4_0_2_5_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [0, 5, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [0, 2, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [0, 2, 5, 8, 9, 10] 5))) ([]))) = SixDet16S4_0_2_5_7_8_9_10Val
  rw [SixDet16S5_0_5_7_8_9_10, SixDet16S5_0_2_7_8_9_10, SixDet16S5_0_2_5_8_9_10]
  all_goals decide +kernel

def SixDet16S4_0_2_6_7_8_9_10Val : UPoly := [(2,[(-1,(0,0,0,0,0,1))]),(3,[(-13,(0,0,0,0,0,1))]),(4,[(-60,(0,0,0,0,0,1))]),(5,[(-1,(0,-1,0,0,0,1)),(-1,(0,0,-1,0,0,1)),(-119,(0,0,0,0,0,1)),(-1,(0,0,1,0,0,1)),(-1,(0,1,0,0,0,1))]),(6,[(-3,(0,-1,0,0,0,1)),(-5,(0,0,-1,0,0,1)),(-95,(0,0,0,0,0,1)),(-5,(0,0,1,0,0,1)),(-3,(0,1,0,0,0,1))]),(7,[(-1,(0,-1,-1,0,0,1)),(-1,(0,-1,0,0,0,1)),(-5,(0,0,-1,0,0,1)),(-21,(0,0,0,0,0,1)),(-5,(0,0,1,0,0,1)),(-1,(0,1,0,0,0,1)),(-1,(0,1,1,0,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S4_0_2_6_7_8_9_10 : detFuel 7 SixDet16M [0, 2, 6, 7, 8, 9, 10] 4 = SixDet16S4_0_2_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [0, 6, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [0, 2, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [0, 2, 6, 8, 9, 10] 5))) ([]))) = SixDet16S4_0_2_6_7_8_9_10Val
  rw [SixDet16S5_0_6_7_8_9_10, SixDet16S5_0_2_7_8_9_10, SixDet16S5_0_2_6_8_9_10]
  all_goals decide +kernel

def SixDet16S4_0_3_4_7_8_9_10Val : UPoly := [(2,[(1,(0,0,0,0,0,1))]),(3,[(13,(0,0,0,0,0,1)),(-1,(1,0,0,0,0,1))]),(4,[(61,(0,0,0,0,0,1)),(-9,(1,0,0,0,0,1))]),(5,[(1,(0,0,-1,0,0,1)),(126,(0,0,0,0,0,1)),(1,(0,0,1,0,0,1)),(-25,(1,0,0,0,0,1)),(-1,(1,1,0,0,0,1))]),(6,[(5,(0,0,-1,0,0,1)),(109,(0,0,0,0,0,1)),(5,(0,0,1,0,0,1)),(-1,(1,0,-1,0,0,1)),(-24,(1,0,0,0,0,1)),(-1,(1,0,1,0,0,1)),(-3,(1,1,0,0,0,1))]),(7,[(5,(0,0,-1,0,0,1)),(28,(0,0,0,0,0,1)),(5,(0,0,1,0,0,1)),(-1,(1,0,-1,0,0,1)),(-6,(1,0,0,0,0,1)),(-1,(1,0,1,0,0,1)),(-1,(1,1,0,0,0,1)),(-1,(1,1,1,0,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S4_0_3_4_7_8_9_10 : detFuel 7 SixDet16M [0, 3, 4, 7, 8, 9, 10] 4 = SixDet16S4_0_3_4_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [0, 4, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet16M [0, 3, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [0, 3, 4, 8, 9, 10] 5))) ([]))) = SixDet16S4_0_3_4_7_8_9_10Val
  rw [SixDet16S5_0_4_7_8_9_10, SixDet16S5_0_3_7_8_9_10, SixDet16S5_0_3_4_8_9_10]
  all_goals decide +kernel

def SixDet16S4_0_3_5_7_8_9_10Val : UPoly := [(3,[(1,(0,0,0,0,0,1))]),(4,[(-1,(-1,0,0,0,1,1)),(10,(0,0,0,0,0,1)),(1,(0,0,0,0,1,1))]),(5,[(-7,(-1,0,0,0,1,1)),(32,(0,0,0,0,0,1)),(7,(0,0,0,0,1,1)),(-1,(0,1,0,0,1,1))]),(6,[(-13,(-1,0,0,0,1,1)),(1,(0,0,-1,0,0,1)),(37,(0,0,0,0,0,1)),(13,(0,0,0,0,1,1)),(1,(0,0,1,0,0,1)),(-3,(0,1,0,0,1,1))]),(7,[(-1,(-1,0,-1,0,1,1)),(-5,(-1,0,0,0,1,1)),(-1,(-1,0,1,0,1,1)),(2,(0,0,-1,0,0,1)),(1,(0,0,-1,0,1,1)),(11,(0,0,0,0,0,1)),(5,(0,0,0,0,1,1)),(2,(0,0,1,0,0,1)),(1,(0,0,1,0,1,1)),(-1,(0,1,0,0,1,1)),(-1,(0,1,1,0,1,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S4_0_3_5_7_8_9_10 : detFuel 7 SixDet16M [0, 3, 5, 7, 8, 9, 10] 4 = SixDet16S4_0_3_5_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [0, 5, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [0, 3, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [0, 3, 5, 8, 9, 10] 5))) ([]))) = SixDet16S4_0_3_5_7_8_9_10Val
  rw [SixDet16S5_0_5_7_8_9_10, SixDet16S5_0_3_7_8_9_10, SixDet16S5_0_3_5_8_9_10]
  all_goals decide +kernel

def typedRow317 : LPoly := [(-1,(0,0,0,0,0,1))]
def typedRow318 : LPoly := [(1,(-1,0,0,0,0,1)),(-13,(0,0,0,0,0,1))]
def typedRow319 : LPoly := [(9,(-1,0,0,0,0,1)),(-60,(0,0,0,0,0,1))]
def typedRow320 : LPoly := [(1,(-1,-1,0,0,0,1)),(25,(-1,0,0,0,0,1)),(-1,(0,-1,0,0,0,1)),(-1,(0,0,-1,0,0,1)),(-119,(0,0,0,0,0,1)),(-1,(0,0,1,0,0,1)),(-1,(0,1,0,0,0,1))]
def typedRow321 : LPoly := [(3,(-1,-1,0,0,0,1)),(1,(-1,0,-1,0,0,1)),(24,(-1,0,0,0,0,1)),(1,(-1,0,1,0,0,1)),(-3,(0,-1,0,0,0,1)),(-5,(0,0,-1,0,0,1)),(-95,(0,0,0,0,0,1)),(-5,(0,0,1,0,0,1)),(-3,(0,1,0,0,0,1))]
def typedRow322 : LPoly := [(1,(-1,-1,-1,0,0,1)),(1,(-1,-1,0,0,0,1)),(1,(-1,0,-1,0,0,1)),(6,(-1,0,0,0,0,1)),(1,(-1,0,1,0,0,1)),(-1,(0,-1,-1,0,0,1)),(-1,(0,-1,0,0,0,1)),(-5,(0,0,-1,0,0,1)),(-21,(0,0,0,0,0,1)),(-5,(0,0,1,0,0,1)),(-1,(0,1,0,0,0,1)),(-1,(0,1,1,0,0,1))]
def SixDet16S4_0_3_6_7_8_9_10Val : UPoly := [(2,typedRow317),(3,typedRow318),(4,typedRow319),(5,typedRow320),(6,typedRow321),(7,typedRow322)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S4_0_3_6_7_8_9_10 : detFuel 7 SixDet16M [0, 3, 6, 7, 8, 9, 10] 4 = SixDet16S4_0_3_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [0, 6, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [0, 3, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [0, 3, 6, 8, 9, 10] 5))) ([]))) = SixDet16S4_0_3_6_7_8_9_10Val
  rw [SixDet16S5_0_6_7_8_9_10, SixDet16S5_0_3_7_8_9_10, SixDet16S5_0_3_6_8_9_10]
  all_goals decide +kernel

def SixDet16S4_0_4_5_7_8_9_10Val : UPoly := [(3,[(1,(0,0,0,0,1,1)),(1,(1,0,0,0,0,1))]),(4,[(9,(0,0,0,0,1,1)),(-1,(0,1,0,0,1,1)),(9,(1,0,0,0,0,1))]),(5,[(27,(0,0,0,0,1,1)),(-6,(0,1,0,0,1,1)),(25,(1,0,0,0,0,1)),(1,(1,1,0,0,0,1))]),(6,[(1,(0,0,-1,0,1,1)),(31,(0,0,0,0,1,1)),(1,(0,0,1,0,1,1)),(-10,(0,1,0,0,1,1)),(-1,(0,1,1,0,1,1)),(1,(1,0,-1,0,0,1)),(24,(1,0,0,0,0,1)),(1,(1,0,1,0,0,1)),(3,(1,1,0,0,0,1))]),(7,[(2,(0,0,-1,0,1,1)),(10,(0,0,0,0,1,1)),(2,(0,0,1,0,1,1)),(-3,(0,1,0,0,1,1)),(-3,(0,1,1,0,1,1)),(1,(1,0,-1,0,0,1)),(6,(1,0,0,0,0,1)),(1,(1,0,1,0,0,1)),(1,(1,1,0,0,0,1)),(1,(1,1,1,0,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S4_0_4_5_7_8_9_10 : detFuel 7 SixDet16M [0, 4, 5, 7, 8, 9, 10] 4 = SixDet16S4_0_4_5_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet16M [0, 5, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [0, 4, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [0, 4, 5, 8, 9, 10] 5))) ([]))) = SixDet16S4_0_4_5_7_8_9_10Val
  rw [SixDet16S5_0_5_7_8_9_10, SixDet16S5_0_4_7_8_9_10, SixDet16S5_0_4_5_8_9_10]
  all_goals decide +kernel

def SixDet16S4_0_4_6_7_8_9_10Val : UPoly := [(1,[(-1,(0,0,0,0,0,1))]),(2,[(-16,(0,0,0,0,0,1))]),(3,[(-97,(0,0,0,0,0,1))]),(4,[(-1,(0,-1,0,0,0,1)),(-1,(0,0,-1,0,0,1)),(-281,(0,0,0,0,0,1)),(-1,(0,0,1,0,0,1)),(-1,(0,1,0,0,0,1))]),(5,[(-5,(0,-1,0,0,0,1)),(-8,(0,0,-1,0,0,1)),(-401,(0,0,0,0,0,1)),(-8,(0,0,1,0,0,1)),(-5,(0,1,0,0,0,1))]),(6,[(-1,(0,-1,-1,0,0,1)),(-7,(0,-1,0,0,0,1)),(-18,(0,0,-1,0,0,1)),(-255,(0,0,0,0,0,1)),(-18,(0,0,1,0,0,1)),(-7,(0,1,0,0,0,1)),(-1,(0,1,1,0,0,1))]),(7,[(-2,(0,-1,-1,0,0,1)),(-2,(0,-1,0,0,0,1)),(-12,(0,0,-1,0,0,1)),(-50,(0,0,0,0,0,1)),(-12,(0,0,1,0,0,1)),(-2,(0,1,0,0,0,1)),(-2,(0,1,1,0,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S4_0_4_6_7_8_9_10 : detFuel 7 SixDet16M [0, 4, 6, 7, 8, 9, 10] 4 = SixDet16S4_0_4_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet16M [0, 6, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [0, 4, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [0, 4, 6, 8, 9, 10] 5))) ([]))) = SixDet16S4_0_4_6_7_8_9_10Val
  rw [SixDet16S5_0_6_7_8_9_10, SixDet16S5_0_4_7_8_9_10, SixDet16S5_0_4_6_8_9_10]
  all_goals decide +kernel

def typedRow323 : LPoly := [(-1,(0,0,0,0,0,1))]
def typedRow324 : LPoly := [(1,(-1,0,0,0,1,1)),(-13,(0,0,0,0,0,1))]
def typedRow325 : LPoly := [(9,(-1,0,0,0,1,1)),(-60,(0,0,0,0,0,1))]
def typedRow326 : LPoly := [(26,(-1,0,0,0,1,1)),(1,(-1,1,0,0,1,1)),(-1,(0,-1,0,0,0,1)),(-1,(0,0,-1,0,0,1)),(-119,(0,0,0,0,0,1)),(-1,(0,0,1,0,0,1)),(-1,(0,1,0,0,0,1))]
def typedRow327 : LPoly := [(1,(-1,0,-1,0,1,1)),(27,(-1,0,0,0,1,1)),(1,(-1,0,1,0,1,1)),(3,(-1,1,0,0,1,1)),(-3,(0,-1,0,0,0,1)),(-5,(0,0,-1,0,0,1)),(-95,(0,0,0,0,0,1)),(-5,(0,0,1,0,0,1)),(-3,(0,1,0,0,0,1))]
def typedRow328 : LPoly := [(2,(-1,0,-1,0,1,1)),(7,(-1,0,0,0,1,1)),(2,(-1,0,1,0,1,1)),(1,(-1,1,0,0,1,1)),(1,(-1,1,1,0,1,1)),(-1,(0,-1,-1,0,0,1)),(-1,(0,-1,0,0,0,1)),(-5,(0,0,-1,0,0,1)),(-21,(0,0,0,0,0,1)),(-5,(0,0,1,0,0,1)),(-1,(0,1,0,0,0,1)),(-1,(0,1,1,0,0,1))]
def SixDet16S4_0_5_6_7_8_9_10Val : UPoly := [(2,typedRow323),(3,typedRow324),(4,typedRow325),(5,typedRow326),(6,typedRow327),(7,typedRow328)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S4_0_5_6_7_8_9_10 : detFuel 7 SixDet16M [0, 5, 6, 7, 8, 9, 10] 4 = SixDet16S4_0_5_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [0, 6, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [0, 5, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [0, 5, 6, 8, 9, 10] 5))) ([]))) = SixDet16S4_0_5_6_7_8_9_10Val
  rw [SixDet16S5_0_6_7_8_9_10, SixDet16S5_0_5_7_8_9_10, SixDet16S5_0_5_6_8_9_10]
  all_goals decide +kernel

def SixDet16S4_1_2_3_7_8_9_10Val : UPoly := [(3,[(-1,(0,0,0,1,0,0))]),(4,[(-10,(0,0,0,1,0,0))]),(5,[(-32,(0,0,0,1,0,0))]),(6,[(-1,(0,0,-1,1,0,0)),(-37,(0,0,0,1,0,0)),(-1,(0,0,1,1,0,0))]),(7,[(-2,(0,0,-1,1,0,0)),(-11,(0,0,0,1,0,0)),(-2,(0,0,1,1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S4_1_2_3_7_8_9_10 : detFuel 7 SixDet16M [1, 2, 3, 7, 8, 9, 10] 4 = SixDet16S4_1_2_3_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet16M [2, 3, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [1, 3, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [1, 2, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [1, 2, 3, 8, 9, 10] 5))) ([])))) = SixDet16S4_1_2_3_7_8_9_10Val
  rw [SixDet16S5_2_3_7_8_9_10, SixDet16S5_1_3_7_8_9_10, SixDet16S5_1_2_7_8_9_10, SixDet16S5_1_2_3_8_9_10]
  all_goals decide +kernel

def SixDet16S4_1_2_4_7_8_9_10Val : UPoly := [(3,[(-1,(1,0,0,1,0,0))]),(4,[(-9,(1,0,0,1,0,0))]),(5,[(-25,(1,0,0,1,0,0)),(-1,(1,1,0,1,0,0))]),(6,[(-1,(1,0,-1,1,0,0)),(-24,(1,0,0,1,0,0)),(-1,(1,0,1,1,0,0)),(-3,(1,1,0,1,0,0))]),(7,[(-1,(1,0,-1,1,0,0)),(-6,(1,0,0,1,0,0)),(-1,(1,0,1,1,0,0)),(-1,(1,1,0,1,0,0)),(-1,(1,1,1,1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S4_1_2_4_7_8_9_10 : detFuel 7 SixDet16M [1, 2, 4, 7, 8, 9, 10] 4 = SixDet16S4_1_2_4_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet16M [2, 4, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [1, 4, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet16M [1, 2, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [1, 2, 4, 8, 9, 10] 5))) ([])))) = SixDet16S4_1_2_4_7_8_9_10Val
  rw [SixDet16S5_2_4_7_8_9_10, SixDet16S5_1_4_7_8_9_10, SixDet16S5_1_2_7_8_9_10, SixDet16S5_1_2_4_8_9_10]
  all_goals decide +kernel

def SixDet16S4_1_2_5_7_8_9_10Val : UPoly := [(4,[(1,(0,0,0,1,1,0))]),(5,[(7,(0,0,0,1,1,0)),(-1,(0,1,0,1,1,0))]),(6,[(13,(0,0,0,1,1,0)),(-3,(0,1,0,1,1,0))]),(7,[(1,(0,0,-1,1,1,0)),(5,(0,0,0,1,1,0)),(1,(0,0,1,1,1,0)),(-1,(0,1,0,1,1,0)),(-1,(0,1,1,1,1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S4_1_2_5_7_8_9_10 : detFuel 7 SixDet16M [1, 2, 5, 7, 8, 9, 10] 4 = SixDet16S4_1_2_5_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet16M [2, 5, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [1, 5, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [1, 2, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [1, 2, 5, 8, 9, 10] 5))) ([])))) = SixDet16S4_1_2_5_7_8_9_10Val
  rw [SixDet16S5_2_5_7_8_9_10, SixDet16S5_1_5_7_8_9_10, SixDet16S5_1_2_7_8_9_10, SixDet16S5_1_2_5_8_9_10]
  all_goals decide +kernel

def SixDet16S4_1_2_6_7_8_9_10Val : UPoly := [(2,[(-1,(0,0,0,1,0,0))]),(3,[(-13,(0,0,0,1,0,0))]),(4,[(-60,(0,0,0,1,0,0))]),(5,[(-1,(0,-1,0,1,0,0)),(-1,(0,0,-1,1,0,0)),(-119,(0,0,0,1,0,0)),(-1,(0,0,1,1,0,0)),(-1,(0,1,0,1,0,0))]),(6,[(-3,(0,-1,0,1,0,0)),(-5,(0,0,-1,1,0,0)),(-95,(0,0,0,1,0,0)),(-5,(0,0,1,1,0,0)),(-3,(0,1,0,1,0,0))]),(7,[(-1,(0,-1,-1,1,0,0)),(-1,(0,-1,0,1,0,0)),(-5,(0,0,-1,1,0,0)),(-21,(0,0,0,1,0,0)),(-5,(0,0,1,1,0,0)),(-1,(0,1,0,1,0,0)),(-1,(0,1,1,1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S4_1_2_6_7_8_9_10 : detFuel 7 SixDet16M [1, 2, 6, 7, 8, 9, 10] 4 = SixDet16S4_1_2_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet16M [2, 6, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [1, 6, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [1, 2, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [1, 2, 6, 8, 9, 10] 5))) ([])))) = SixDet16S4_1_2_6_7_8_9_10Val
  rw [SixDet16S5_2_6_7_8_9_10, SixDet16S5_1_6_7_8_9_10, SixDet16S5_1_2_7_8_9_10, SixDet16S5_1_2_6_8_9_10]
  all_goals decide +kernel

def SixDet16S4_1_3_4_7_8_9_10Val : UPoly := [(2,[(1,(0,0,0,1,0,0))]),(3,[(12,(0,0,0,1,0,0)),(-1,(1,0,0,1,0,0))]),(4,[(51,(0,0,0,1,0,0)),(1,(1,0,0,1,-1,0)),(-9,(1,0,0,1,0,0))]),(5,[(1,(0,0,-1,1,0,0)),(94,(0,0,0,1,0,0)),(1,(0,0,1,1,0,0)),(7,(1,0,0,1,-1,0)),(-25,(1,0,0,1,0,0)),(-1,(1,1,0,1,0,0))]),(6,[(4,(0,0,-1,1,0,0)),(72,(0,0,0,1,0,0)),(4,(0,0,1,1,0,0)),(-1,(1,0,-1,1,0,0)),(13,(1,0,0,1,-1,0)),(-24,(1,0,0,1,0,0)),(-1,(1,0,1,1,0,0)),(-3,(1,1,0,1,0,0))]),(7,[(3,(0,0,-1,1,0,0)),(17,(0,0,0,1,0,0)),(3,(0,0,1,1,0,0)),(1,(1,0,-1,1,-1,0)),(-1,(1,0,-1,1,0,0)),(5,(1,0,0,1,-1,0)),(-6,(1,0,0,1,0,0)),(1,(1,0,1,1,-1,0)),(-1,(1,0,1,1,0,0)),(-1,(1,1,0,1,0,0)),(-1,(1,1,1,1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S4_1_3_4_7_8_9_10 : detFuel 7 SixDet16M [1, 3, 4, 7, 8, 9, 10] 4 = SixDet16S4_1_3_4_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet16M [3, 4, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [1, 4, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet16M [1, 3, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [1, 3, 4, 8, 9, 10] 5))) ([])))) = SixDet16S4_1_3_4_7_8_9_10Val
  rw [SixDet16S5_3_4_7_8_9_10, SixDet16S5_1_4_7_8_9_10, SixDet16S5_1_3_7_8_9_10, SixDet16S5_1_3_4_8_9_10]
  all_goals decide +kernel

def SixDet16S4_1_3_5_7_8_9_10Val : UPoly := [(2,[(-1,(0,0,0,1,0,0))]),(3,[(-12,(0,0,0,1,0,0))]),(4,[(-1,(-1,0,0,1,1,0)),(-51,(0,0,0,1,0,0)),(1,(0,0,0,1,1,0))]),(5,[(-7,(-1,0,0,1,1,0)),(-1,(0,0,-1,1,0,0)),(-94,(0,0,0,1,0,0)),(7,(0,0,0,1,1,0)),(-1,(0,0,1,1,0,0)),(-1,(0,1,0,1,1,0))]),(6,[(-13,(-1,0,0,1,1,0)),(-4,(0,0,-1,1,0,0)),(-72,(0,0,0,1,0,0)),(13,(0,0,0,1,1,0)),(-4,(0,0,1,1,0,0)),(-3,(0,1,0,1,1,0))]),(7,[(-1,(-1,0,-1,1,1,0)),(-5,(-1,0,0,1,1,0)),(-1,(-1,0,1,1,1,0)),(-3,(0,0,-1,1,0,0)),(1,(0,0,-1,1,1,0)),(-17,(0,0,0,1,0,0)),(5,(0,0,0,1,1,0)),(-3,(0,0,1,1,0,0)),(1,(0,0,1,1,1,0)),(-1,(0,1,0,1,1,0)),(-1,(0,1,1,1,1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S4_1_3_5_7_8_9_10 : detFuel 7 SixDet16M [1, 3, 5, 7, 8, 9, 10] 4 = SixDet16S4_1_3_5_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet16M [3, 5, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [1, 5, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [1, 3, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [1, 3, 5, 8, 9, 10] 5))) ([])))) = SixDet16S4_1_3_5_7_8_9_10Val
  rw [SixDet16S5_3_5_7_8_9_10, SixDet16S5_1_5_7_8_9_10, SixDet16S5_1_3_7_8_9_10, SixDet16S5_1_3_5_8_9_10]
  all_goals decide +kernel

def typedRow329 : LPoly := [(-1,(0,0,0,1,0,0))]
def typedRow330 : LPoly := [(1,(-1,0,0,1,0,0)),(-13,(0,0,0,1,0,0))]
def typedRow331 : LPoly := [(9,(-1,0,0,1,0,0)),(1,(0,0,0,1,-1,0)),(-60,(0,0,0,1,0,0))]
def typedRow332 : LPoly := [(1,(-1,-1,0,1,0,0)),(25,(-1,0,0,1,0,0)),(-1,(0,-1,0,1,-1,0)),(-1,(0,-1,0,1,0,0)),(-1,(0,0,-1,1,0,0)),(7,(0,0,0,1,-1,0)),(-119,(0,0,0,1,0,0)),(-1,(0,0,1,1,0,0)),(-1,(0,1,0,1,0,0))]
def typedRow333 : LPoly := [(3,(-1,-1,0,1,0,0)),(1,(-1,0,-1,1,0,0)),(24,(-1,0,0,1,0,0)),(1,(-1,0,1,1,0,0)),(-3,(0,-1,0,1,-1,0)),(-3,(0,-1,0,1,0,0)),(-5,(0,0,-1,1,0,0)),(13,(0,0,0,1,-1,0)),(-95,(0,0,0,1,0,0)),(-5,(0,0,1,1,0,0)),(-3,(0,1,0,1,0,0))]
def typedRow334 : LPoly := [(1,(-1,-1,-1,1,0,0)),(1,(-1,-1,0,1,0,0)),(1,(-1,0,-1,1,0,0)),(6,(-1,0,0,1,0,0)),(1,(-1,0,1,1,0,0)),(-1,(0,-1,-1,1,-1,0)),(-1,(0,-1,-1,1,0,0)),(-1,(0,-1,0,1,-1,0)),(-1,(0,-1,0,1,0,0)),(1,(0,0,-1,1,-1,0)),(-5,(0,0,-1,1,0,0)),(5,(0,0,0,1,-1,0)),(-21,(0,0,0,1,0,0)),(1,(0,0,1,1,-1,0)),(-5,(0,0,1,1,0,0)),(-1,(0,1,0,1,0,0)),(-1,(0,1,1,1,0,0))]
def SixDet16S4_1_3_6_7_8_9_10Val : UPoly := [(2,typedRow329),(3,typedRow330),(4,typedRow331),(5,typedRow332),(6,typedRow333),(7,typedRow334)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S4_1_3_6_7_8_9_10 : detFuel 7 SixDet16M [1, 3, 6, 7, 8, 9, 10] 4 = SixDet16S4_1_3_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet16M [3, 6, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [1, 6, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [1, 3, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [1, 3, 6, 8, 9, 10] 5))) ([])))) = SixDet16S4_1_3_6_7_8_9_10Val
  rw [SixDet16S5_3_6_7_8_9_10, SixDet16S5_1_6_7_8_9_10, SixDet16S5_1_3_7_8_9_10, SixDet16S5_1_3_6_8_9_10]
  all_goals decide +kernel

def typedRow335 : LPoly := [(-1,(1,0,0,1,0,0))]
def typedRow336 : LPoly := [(1,(0,0,0,1,1,0)),(-11,(1,0,0,1,0,0))]
def typedRow337 : LPoly := [(8,(0,0,0,1,1,0)),(-1,(0,1,0,1,1,0)),(-42,(1,0,0,1,0,0)),(-1,(1,1,0,1,0,0))]
def typedRow338 : LPoly := [(20,(0,0,0,1,1,0)),(-5,(0,1,0,1,1,0)),(-1,(1,0,-1,1,0,0)),(-67,(1,0,0,1,0,0)),(-1,(1,0,1,1,0,0)),(-5,(1,1,0,1,0,0))]
def typedRow339 : LPoly := [(1,(0,0,-1,1,1,0)),(18,(0,0,0,1,1,0)),(1,(0,0,1,1,1,0)),(-7,(0,1,0,1,1,0)),(-1,(0,1,1,1,1,0)),(-3,(1,0,-1,1,0,0)),(-41,(1,0,0,1,0,0)),(-3,(1,0,1,1,0,0)),(-7,(1,1,0,1,0,0)),(-1,(1,1,1,1,0,0))]
def typedRow340 : LPoly := [(1,(0,0,-1,1,1,0)),(5,(0,0,0,1,1,0)),(1,(0,0,1,1,1,0)),(-2,(0,1,0,1,1,0)),(-2,(0,1,1,1,1,0)),(-1,(1,0,-1,1,0,0)),(-7,(1,0,0,1,0,0)),(-1,(1,0,1,1,0,0)),(-2,(1,1,0,1,0,0)),(-2,(1,1,1,1,0,0))]
def SixDet16S4_1_4_5_7_8_9_10Val : UPoly := [(2,typedRow335),(3,typedRow336),(4,typedRow337),(5,typedRow338),(6,typedRow339),(7,typedRow340)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S4_1_4_5_7_8_9_10 : detFuel 7 SixDet16M [1, 4, 5, 7, 8, 9, 10] 4 = SixDet16S4_1_4_5_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet16M [4, 5, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet16M [1, 5, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [1, 4, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [1, 4, 5, 8, 9, 10] 5))) ([])))) = SixDet16S4_1_4_5_7_8_9_10Val
  rw [SixDet16S5_4_5_7_8_9_10, SixDet16S5_1_5_7_8_9_10, SixDet16S5_1_4_7_8_9_10, SixDet16S5_1_4_5_8_9_10]
  all_goals decide +kernel

def typedRow341 : LPoly := [(-1,(0,0,0,1,0,0))]
def typedRow342 : LPoly := [(-15,(0,0,0,1,0,0))]
def typedRow343 : LPoly := [(-84,(0,0,0,1,0,0)),(-1,(1,0,0,1,-1,0))]
def typedRow344 : LPoly := [(-1,(0,-1,0,1,0,0)),(-1,(0,0,-1,1,0,0)),(-221,(0,0,0,1,0,0)),(-1,(0,0,1,1,0,0)),(-1,(0,1,0,1,0,0)),(-9,(1,0,0,1,-1,0))]
def typedRow345 : LPoly := [(-4,(0,-1,0,1,0,0)),(-7,(0,0,-1,1,0,0)),(-282,(0,0,0,1,0,0)),(-7,(0,0,1,1,0,0)),(-4,(0,1,0,1,0,0)),(-1,(1,-1,0,1,-1,0)),(-26,(1,0,0,1,-1,0))]
def typedRow346 : LPoly := [(-1,(0,-1,-1,1,0,0)),(-4,(0,-1,0,1,0,0)),(-13,(0,0,-1,1,0,0)),(-160,(0,0,0,1,0,0)),(-13,(0,0,1,1,0,0)),(-4,(0,1,0,1,0,0)),(-1,(0,1,1,1,0,0)),(-3,(1,-1,0,1,-1,0)),(-1,(1,0,-1,1,-1,0)),(-27,(1,0,0,1,-1,0)),(-1,(1,0,1,1,-1,0))]
def typedRow347 : LPoly := [(-1,(0,-1,-1,1,0,0)),(-1,(0,-1,0,1,0,0)),(-7,(0,0,-1,1,0,0)),(-29,(0,0,0,1,0,0)),(-7,(0,0,1,1,0,0)),(-1,(0,1,0,1,0,0)),(-1,(0,1,1,1,0,0)),(-1,(1,-1,-1,1,-1,0)),(-1,(1,-1,0,1,-1,0)),(-2,(1,0,-1,1,-1,0)),(-7,(1,0,0,1,-1,0)),(-2,(1,0,1,1,-1,0))]
def SixDet16S4_1_4_6_7_8_9_10Val : UPoly := [(1,typedRow341),(2,typedRow342),(3,typedRow343),(4,typedRow344),(5,typedRow345),(6,typedRow346),(7,typedRow347)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S4_1_4_6_7_8_9_10 : detFuel 7 SixDet16M [1, 4, 6, 7, 8, 9, 10] 4 = SixDet16S4_1_4_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet16M [4, 6, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet16M [1, 6, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [1, 4, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [1, 4, 6, 8, 9, 10] 5))) ([])))) = SixDet16S4_1_4_6_7_8_9_10Val
  rw [SixDet16S5_4_6_7_8_9_10, SixDet16S5_1_6_7_8_9_10, SixDet16S5_1_4_7_8_9_10, SixDet16S5_1_4_6_8_9_10]
  all_goals decide +kernel

def typedRow348 : LPoly := [(1,(0,0,0,1,0,0))]
def typedRow349 : LPoly := [(15,(0,0,0,1,0,0))]
def typedRow350 : LPoly := [(1,(-1,0,0,1,1,0)),(85,(0,0,0,1,0,0))]
def typedRow351 : LPoly := [(9,(-1,0,0,1,1,0)),(1,(0,-1,0,1,0,0)),(1,(0,0,-1,1,0,0)),(229,(0,0,0,1,0,0)),(1,(0,0,1,1,0,0)),(1,(0,1,0,1,0,0))]
def typedRow352 : LPoly := [(26,(-1,0,0,1,1,0)),(1,(-1,1,0,1,1,0)),(5,(0,-1,0,1,0,0)),(7,(0,0,-1,1,0,0)),(300,(0,0,0,1,0,0)),(7,(0,0,1,1,0,0)),(5,(0,1,0,1,0,0))]
def typedRow353 : LPoly := [(1,(-1,0,-1,1,1,0)),(27,(-1,0,0,1,1,0)),(1,(-1,0,1,1,1,0)),(3,(-1,1,0,1,1,0)),(1,(0,-1,-1,1,0,0)),(7,(0,-1,0,1,0,0)),(14,(0,0,-1,1,0,0)),(171,(0,0,0,1,0,0)),(14,(0,0,1,1,0,0)),(7,(0,1,0,1,0,0)),(1,(0,1,1,1,0,0))]
def typedRow354 : LPoly := [(2,(-1,0,-1,1,1,0)),(7,(-1,0,0,1,1,0)),(2,(-1,0,1,1,1,0)),(1,(-1,1,0,1,1,0)),(1,(-1,1,1,1,1,0)),(2,(0,-1,-1,1,0,0)),(2,(0,-1,0,1,0,0)),(7,(0,0,-1,1,0,0)),(30,(0,0,0,1,0,0)),(7,(0,0,1,1,0,0)),(2,(0,1,0,1,0,0)),(2,(0,1,1,1,0,0))]
def SixDet16S4_1_5_6_7_8_9_10Val : UPoly := [(1,typedRow348),(2,typedRow349),(3,typedRow350),(4,typedRow351),(5,typedRow352),(6,typedRow353),(7,typedRow354)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S4_1_5_6_7_8_9_10 : detFuel 7 SixDet16M [1, 5, 6, 7, 8, 9, 10] 4 = SixDet16S4_1_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet16M [5, 6, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [1, 6, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [1, 5, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [1, 5, 6, 8, 9, 10] 5))) ([])))) = SixDet16S4_1_5_6_7_8_9_10Val
  rw [SixDet16S5_5_6_7_8_9_10, SixDet16S5_1_6_7_8_9_10, SixDet16S5_1_5_7_8_9_10, SixDet16S5_1_5_6_8_9_10]
  all_goals decide +kernel

def SixDet16S4_2_3_4_7_8_9_10Val : UPoly := [(3,[(-1,(0,0,0,0,0,0))]),(4,[(-10,(0,0,0,0,0,0)),(1,(1,0,0,0,-1,0))]),(5,[(-32,(0,0,0,0,0,0)),(7,(1,0,0,0,-1,0))]),(6,[(-1,(0,0,-1,0,0,0)),(-37,(0,0,0,0,0,0)),(-1,(0,0,1,0,0,0)),(13,(1,0,0,0,-1,0))]),(7,[(-2,(0,0,-1,0,0,0)),(-11,(0,0,0,0,0,0)),(-2,(0,0,1,0,0,0)),(1,(1,0,-1,0,-1,0)),(5,(1,0,0,0,-1,0)),(1,(1,0,1,0,-1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S4_2_3_4_7_8_9_10 : detFuel 7 SixDet16M [2, 3, 4, 7, 8, 9, 10] 4 = SixDet16S4_2_3_4_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [3, 4, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [2, 4, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet16M [2, 3, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [2, 3, 4, 8, 9, 10] 5))) ([])))) = SixDet16S4_2_3_4_7_8_9_10Val
  rw [SixDet16S5_3_4_7_8_9_10, SixDet16S5_2_4_7_8_9_10, SixDet16S5_2_3_7_8_9_10, SixDet16S5_2_3_4_8_9_10]
  all_goals decide +kernel

def SixDet16S4_2_3_5_7_8_9_10Val : UPoly := [(2,[(-1,(0,0,0,0,0,0))]),(3,[(-13,(0,0,0,0,0,0))]),(4,[(-61,(0,0,0,0,0,0))]),(5,[(-1,(0,0,-1,0,0,0)),(-126,(0,0,0,0,0,0)),(-1,(0,0,1,0,0,0))]),(6,[(-5,(0,0,-1,0,0,0)),(-109,(0,0,0,0,0,0)),(-5,(0,0,1,0,0,0))]),(7,[(-5,(0,0,-1,0,0,0)),(-28,(0,0,0,0,0,0)),(-5,(0,0,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S4_2_3_5_7_8_9_10 : detFuel 7 SixDet16M [2, 3, 5, 7, 8, 9, 10] 4 = SixDet16S4_2_3_5_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [3, 5, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [2, 5, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [2, 3, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [2, 3, 5, 8, 9, 10] 5))) ([])))) = SixDet16S4_2_3_5_7_8_9_10Val
  rw [SixDet16S5_3_5_7_8_9_10, SixDet16S5_2_5_7_8_9_10, SixDet16S5_2_3_7_8_9_10, SixDet16S5_2_3_5_8_9_10]
  all_goals decide +kernel

def SixDet16S4_2_3_6_7_8_9_10Val : UPoly := [(4,[(1,(0,0,0,0,-1,0))]),(5,[(-1,(0,-1,0,0,-1,0)),(7,(0,0,0,0,-1,0))]),(6,[(-3,(0,-1,0,0,-1,0)),(13,(0,0,0,0,-1,0))]),(7,[(-1,(0,-1,-1,0,-1,0)),(-1,(0,-1,0,0,-1,0)),(1,(0,0,-1,0,-1,0)),(5,(0,0,0,0,-1,0)),(1,(0,0,1,0,-1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S4_2_3_6_7_8_9_10 : detFuel 7 SixDet16M [2, 3, 6, 7, 8, 9, 10] 4 = SixDet16S4_2_3_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [3, 6, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [2, 6, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [2, 3, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [2, 3, 6, 8, 9, 10] 5))) ([])))) = SixDet16S4_2_3_6_7_8_9_10Val
  rw [SixDet16S5_3_6_7_8_9_10, SixDet16S5_2_6_7_8_9_10, SixDet16S5_2_3_7_8_9_10, SixDet16S5_2_3_6_8_9_10]
  all_goals decide +kernel

def SixDet16S4_2_4_5_7_8_9_10Val : UPoly := [(2,[(-1,(1,0,0,0,0,0))]),(3,[(-12,(1,0,0,0,0,0))]),(4,[(-1,(0,0,0,0,1,0)),(-51,(1,0,0,0,0,0)),(-1,(1,1,0,0,0,0))]),(5,[(-7,(0,0,0,0,1,0)),(1,(0,1,0,0,1,0)),(-1,(1,0,-1,0,0,0)),(-92,(1,0,0,0,0,0)),(-1,(1,0,1,0,0,0)),(-6,(1,1,0,0,0,0))]),(6,[(-13,(0,0,0,0,1,0)),(3,(0,1,0,0,1,0)),(-4,(1,0,-1,0,0,0)),(-65,(1,0,0,0,0,0)),(-4,(1,0,1,0,0,0)),(-10,(1,1,0,0,0,0)),(-1,(1,1,1,0,0,0))]),(7,[(-1,(0,0,-1,0,1,0)),(-5,(0,0,0,0,1,0)),(-1,(0,0,1,0,1,0)),(1,(0,1,0,0,1,0)),(1,(0,1,1,0,1,0)),(-2,(1,0,-1,0,0,0)),(-13,(1,0,0,0,0,0)),(-2,(1,0,1,0,0,0)),(-3,(1,1,0,0,0,0)),(-3,(1,1,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S4_2_4_5_7_8_9_10 : detFuel 7 SixDet16M [2, 4, 5, 7, 8, 9, 10] 4 = SixDet16S4_2_4_5_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [4, 5, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet16M [2, 5, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [2, 4, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [2, 4, 5, 8, 9, 10] 5))) ([])))) = SixDet16S4_2_4_5_7_8_9_10Val
  rw [SixDet16S5_4_5_7_8_9_10, SixDet16S5_2_5_7_8_9_10, SixDet16S5_2_4_7_8_9_10, SixDet16S5_2_4_5_8_9_10]
  all_goals decide +kernel

def typedRow355 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow356 : LPoly := [(13,(0,0,0,0,0,0)),(-1,(1,0,0,0,-1,0))]
def typedRow357 : LPoly := [(60,(0,0,0,0,0,0)),(-9,(1,0,0,0,-1,0))]
def typedRow358 : LPoly := [(1,(0,-1,0,0,0,0)),(1,(0,0,-1,0,0,0)),(119,(0,0,0,0,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,0)),(-1,(1,-1,0,0,-1,0)),(-26,(1,0,0,0,-1,0))]
def typedRow359 : LPoly := [(3,(0,-1,0,0,0,0)),(5,(0,0,-1,0,0,0)),(95,(0,0,0,0,0,0)),(5,(0,0,1,0,0,0)),(3,(0,1,0,0,0,0)),(-3,(1,-1,0,0,-1,0)),(-1,(1,0,-1,0,-1,0)),(-27,(1,0,0,0,-1,0)),(-1,(1,0,1,0,-1,0))]
def typedRow360 : LPoly := [(1,(0,-1,-1,0,0,0)),(1,(0,-1,0,0,0,0)),(5,(0,0,-1,0,0,0)),(21,(0,0,0,0,0,0)),(5,(0,0,1,0,0,0)),(1,(0,1,0,0,0,0)),(1,(0,1,1,0,0,0)),(-1,(1,-1,-1,0,-1,0)),(-1,(1,-1,0,0,-1,0)),(-2,(1,0,-1,0,-1,0)),(-7,(1,0,0,0,-1,0)),(-2,(1,0,1,0,-1,0))]
def SixDet16S4_2_4_6_7_8_9_10Val : UPoly := [(2,typedRow355),(3,typedRow356),(4,typedRow357),(5,typedRow358),(6,typedRow359),(7,typedRow360)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S4_2_4_6_7_8_9_10 : detFuel 7 SixDet16M [2, 4, 6, 7, 8, 9, 10] 4 = SixDet16S4_2_4_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [4, 6, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet16M [2, 6, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [2, 4, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [2, 4, 6, 8, 9, 10] 5))) ([])))) = SixDet16S4_2_4_6_7_8_9_10Val
  rw [SixDet16S5_4_6_7_8_9_10, SixDet16S5_2_6_7_8_9_10, SixDet16S5_2_4_7_8_9_10, SixDet16S5_2_4_6_8_9_10]
  all_goals decide +kernel

def SixDet16S4_2_5_6_7_8_9_10Val : UPoly := [(1,[(1,(0,0,0,0,0,0))]),(2,[(16,(0,0,0,0,0,0))]),(3,[(98,(0,0,0,0,0,0))]),(4,[(1,(0,-1,0,0,0,0)),(1,(0,0,-1,0,0,0)),(289,(0,0,0,0,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,0))]),(5,[(6,(0,-1,0,0,0,0)),(8,(0,0,-1,0,0,0)),(419,(0,0,0,0,0,0)),(8,(0,0,1,0,0,0)),(6,(0,1,0,0,0,0))]),(6,[(1,(0,-1,-1,0,0,0)),(10,(0,-1,0,0,0,0)),(19,(0,0,-1,0,0,0)),(266,(0,0,0,0,0,0)),(19,(0,0,1,0,0,0)),(10,(0,1,0,0,0,0)),(1,(0,1,1,0,0,0))]),(7,[(3,(0,-1,-1,0,0,0)),(3,(0,-1,0,0,0,0)),(12,(0,0,-1,0,0,0)),(51,(0,0,0,0,0,0)),(12,(0,0,1,0,0,0)),(3,(0,1,0,0,0,0)),(3,(0,1,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S4_2_5_6_7_8_9_10 : detFuel 7 SixDet16M [2, 5, 6, 7, 8, 9, 10] 4 = SixDet16S4_2_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [5, 6, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [2, 6, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [2, 5, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [2, 5, 6, 8, 9, 10] 5))) ([])))) = SixDet16S4_2_5_6_7_8_9_10Val
  rw [SixDet16S5_5_6_7_8_9_10, SixDet16S5_2_6_7_8_9_10, SixDet16S5_2_5_7_8_9_10, SixDet16S5_2_5_6_8_9_10]
  all_goals decide +kernel

def typedRow361 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow362 : LPoly := [(16,(0,0,0,0,0,0)),(-1,(1,0,0,0,0,0))]
def typedRow363 : LPoly := [(98,(0,0,0,0,0,0)),(-12,(1,0,0,0,0,0))]
def typedRow364 : LPoly := [(1,(-1,0,0,0,1,0)),(1,(0,0,-1,0,0,0)),(289,(0,0,0,0,0,0)),(-1,(0,0,0,0,1,0)),(1,(0,0,1,0,0,0)),(1,(1,0,0,0,-1,0)),(-51,(1,0,0,0,0,0)),(-1,(1,1,0,0,0,0))]
def typedRow365 : LPoly := [(7,(-1,0,0,0,1,0)),(8,(0,0,-1,0,0,0)),(421,(0,0,0,0,0,0)),(-7,(0,0,0,0,1,0)),(8,(0,0,1,0,0,0)),(1,(0,1,0,0,1,0)),(-1,(1,0,-1,0,0,0)),(7,(1,0,0,0,-1,0)),(-92,(1,0,0,0,0,0)),(-1,(1,0,1,0,0,0)),(-6,(1,1,0,0,0,0))]
def typedRow366 : LPoly := [(13,(-1,0,0,0,1,0)),(18,(0,0,-1,0,0,0)),(274,(0,0,0,0,0,0)),(-13,(0,0,0,0,1,0)),(18,(0,0,1,0,0,0)),(3,(0,1,0,0,1,0)),(-4,(1,0,-1,0,0,0)),(13,(1,0,0,0,-1,0)),(-65,(1,0,0,0,0,0)),(-4,(1,0,1,0,0,0)),(-10,(1,1,0,0,0,0)),(-1,(1,1,1,0,0,0))]
def typedRow367 : LPoly := [(1,(-1,0,-1,0,1,0)),(5,(-1,0,0,0,1,0)),(1,(-1,0,1,0,1,0)),(10,(0,0,-1,0,0,0)),(-1,(0,0,-1,0,1,0)),(58,(0,0,0,0,0,0)),(-5,(0,0,0,0,1,0)),(10,(0,0,1,0,0,0)),(-1,(0,0,1,0,1,0)),(1,(0,1,0,0,1,0)),(1,(0,1,1,0,1,0)),(1,(1,0,-1,0,-1,0)),(-2,(1,0,-1,0,0,0)),(5,(1,0,0,0,-1,0)),(-13,(1,0,0,0,0,0)),(1,(1,0,1,0,-1,0)),(-2,(1,0,1,0,0,0)),(-3,(1,1,0,0,0,0)),(-3,(1,1,1,0,0,0))]
def SixDet16S4_3_4_5_7_8_9_10Val : UPoly := [(1,typedRow361),(2,typedRow362),(3,typedRow363),(4,typedRow364),(5,typedRow365),(6,typedRow366),(7,typedRow367)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S4_3_4_5_7_8_9_10 : detFuel 7 SixDet16M [3, 4, 5, 7, 8, 9, 10] 4 = SixDet16S4_3_4_5_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [4, 5, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet16M [3, 5, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [3, 4, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [3, 4, 5, 8, 9, 10] 5))) ([])))) = SixDet16S4_3_4_5_7_8_9_10Val
  rw [SixDet16S5_4_5_7_8_9_10, SixDet16S5_3_5_7_8_9_10, SixDet16S5_3_4_7_8_9_10, SixDet16S5_3_4_5_8_9_10]
  all_goals decide +kernel

def typedRow368 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow369 : LPoly := [(-1,(-1,0,0,0,0,0)),(-1,(0,0,0,0,-1,0)),(13,(0,0,0,0,0,0)),(-1,(1,0,0,0,-1,0))]
def typedRow370 : LPoly := [(-9,(-1,0,0,0,0,0)),(1,(0,-1,0,0,-1,0)),(-9,(0,0,0,0,-1,0)),(60,(0,0,0,0,0,0)),(-9,(1,0,0,0,-1,0))]
def typedRow371 : LPoly := [(-1,(-1,-1,0,0,0,0)),(-25,(-1,0,0,0,0,0)),(6,(0,-1,0,0,-1,0)),(1,(0,-1,0,0,0,0)),(1,(0,0,-1,0,0,0)),(-27,(0,0,0,0,-1,0)),(119,(0,0,0,0,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,0)),(-1,(1,-1,0,0,-1,0)),(-26,(1,0,0,0,-1,0))]
def typedRow372 : LPoly := [(-3,(-1,-1,0,0,0,0)),(-1,(-1,0,-1,0,0,0)),(-24,(-1,0,0,0,0,0)),(-1,(-1,0,1,0,0,0)),(1,(0,-1,-1,0,-1,0)),(10,(0,-1,0,0,-1,0)),(3,(0,-1,0,0,0,0)),(-1,(0,0,-1,0,-1,0)),(5,(0,0,-1,0,0,0)),(-31,(0,0,0,0,-1,0)),(95,(0,0,0,0,0,0)),(-1,(0,0,1,0,-1,0)),(5,(0,0,1,0,0,0)),(3,(0,1,0,0,0,0)),(-3,(1,-1,0,0,-1,0)),(-1,(1,0,-1,0,-1,0)),(-27,(1,0,0,0,-1,0)),(-1,(1,0,1,0,-1,0))]
def typedRow373 : LPoly := [(-1,(-1,-1,-1,0,0,0)),(-1,(-1,-1,0,0,0,0)),(-1,(-1,0,-1,0,0,0)),(-6,(-1,0,0,0,0,0)),(-1,(-1,0,1,0,0,0)),(3,(0,-1,-1,0,-1,0)),(1,(0,-1,-1,0,0,0)),(3,(0,-1,0,0,-1,0)),(1,(0,-1,0,0,0,0)),(-2,(0,0,-1,0,-1,0)),(5,(0,0,-1,0,0,0)),(-10,(0,0,0,0,-1,0)),(21,(0,0,0,0,0,0)),(-2,(0,0,1,0,-1,0)),(5,(0,0,1,0,0,0)),(1,(0,1,0,0,0,0)),(1,(0,1,1,0,0,0)),(-1,(1,-1,-1,0,-1,0)),(-1,(1,-1,0,0,-1,0)),(-2,(1,0,-1,0,-1,0))]
def typedRow374 : LPoly := [(-7,(1,0,0,0,-1,0)),(-2,(1,0,1,0,-1,0))]
def typedRow375 : LPoly := (typedRow373++typedRow374)
def SixDet16S4_3_4_6_7_8_9_10Val : UPoly := [(2,typedRow368),(3,typedRow369),(4,typedRow370),(5,typedRow371),(6,typedRow372),(7,typedRow375)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S4_3_4_6_7_8_9_10 : detFuel 7 SixDet16M [3, 4, 6, 7, 8, 9, 10] 4 = SixDet16S4_3_4_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [4, 6, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet16M [3, 6, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [3, 4, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [3, 4, 6, 8, 9, 10] 5))) ([])))) = SixDet16S4_3_4_6_7_8_9_10Val
  rw [SixDet16S5_4_6_7_8_9_10, SixDet16S5_3_6_7_8_9_10, SixDet16S5_3_4_7_8_9_10, SixDet16S5_3_4_6_8_9_10]
  all_goals decide +kernel

def typedRow376 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow377 : LPoly := [(-1,(-1,0,0,0,0,0)),(16,(0,0,0,0,0,0))]
def typedRow378 : LPoly := [(-12,(-1,0,0,0,0,0)),(98,(0,0,0,0,0,0))]
def typedRow379 : LPoly := [(-1,(-1,-1,0,0,0,0)),(-51,(-1,0,0,0,0,0)),(1,(0,-1,0,0,0,0)),(1,(0,0,-1,0,0,0)),(-1,(0,0,0,0,-1,0)),(289,(0,0,0,0,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,0))]
def typedRow380 : LPoly := [(-6,(-1,-1,0,0,0,0)),(-1,(-1,0,-1,0,0,0)),(-92,(-1,0,0,0,0,0)),(-1,(-1,0,1,0,0,0)),(1,(0,-1,0,0,-1,0)),(6,(0,-1,0,0,0,0)),(8,(0,0,-1,0,0,0)),(-7,(0,0,0,0,-1,0)),(419,(0,0,0,0,0,0)),(8,(0,0,1,0,0,0)),(6,(0,1,0,0,0,0))]
def typedRow381 : LPoly := [(-1,(-1,-1,-1,0,0,0)),(-10,(-1,-1,0,0,0,0)),(-4,(-1,0,-1,0,0,0)),(-65,(-1,0,0,0,0,0)),(-4,(-1,0,1,0,0,0)),(1,(0,-1,-1,0,0,0)),(3,(0,-1,0,0,-1,0)),(10,(0,-1,0,0,0,0)),(19,(0,0,-1,0,0,0)),(-13,(0,0,0,0,-1,0)),(266,(0,0,0,0,0,0)),(19,(0,0,1,0,0,0)),(10,(0,1,0,0,0,0)),(1,(0,1,1,0,0,0))]
def typedRow382 : LPoly := [(-3,(-1,-1,-1,0,0,0)),(-3,(-1,-1,0,0,0,0)),(-2,(-1,0,-1,0,0,0)),(-13,(-1,0,0,0,0,0)),(-2,(-1,0,1,0,0,0)),(1,(0,-1,-1,0,-1,0)),(3,(0,-1,-1,0,0,0)),(1,(0,-1,0,0,-1,0)),(3,(0,-1,0,0,0,0)),(-1,(0,0,-1,0,-1,0)),(12,(0,0,-1,0,0,0)),(-5,(0,0,0,0,-1,0)),(51,(0,0,0,0,0,0)),(-1,(0,0,1,0,-1,0)),(12,(0,0,1,0,0,0)),(3,(0,1,0,0,0,0)),(3,(0,1,1,0,0,0))]
def SixDet16S4_3_5_6_7_8_9_10Val : UPoly := [(1,typedRow376),(2,typedRow377),(3,typedRow378),(4,typedRow379),(5,typedRow380),(6,typedRow381),(7,typedRow382)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S4_3_5_6_7_8_9_10 : detFuel 7 SixDet16M [3, 5, 6, 7, 8, 9, 10] 4 = SixDet16S4_3_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [5, 6, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [3, 6, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [3, 5, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [3, 5, 6, 8, 9, 10] 5))) ([])))) = SixDet16S4_3_5_6_7_8_9_10Val
  rw [SixDet16S5_5_6_7_8_9_10, SixDet16S5_3_6_7_8_9_10, SixDet16S5_3_5_7_8_9_10, SixDet16S5_3_5_6_8_9_10]
  all_goals decide +kernel

def typedRow383 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow384 : LPoly := [(19,(0,0,0,0,0,0))]
def typedRow385 : LPoly := [(143,(0,0,0,0,0,0))]
def typedRow386 : LPoly := [(1,(-1,0,0,0,1,0)),(1,(0,-1,0,0,0,0)),(1,(0,0,-1,0,0,0)),(546,(0,0,0,0,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,0)),(1,(1,0,0,0,-1,0))]
def typedRow387 : LPoly := [(9,(-1,0,0,0,1,0)),(8,(0,-1,0,0,0,0)),(11,(0,0,-1,0,0,0)),(1122,(0,0,0,0,0,0)),(11,(0,0,1,0,0,0)),(8,(0,1,0,0,0,0)),(9,(1,0,0,0,-1,0))]
def typedRow388 : LPoly := [(26,(-1,0,0,0,1,0)),(1,(-1,1,0,0,1,0)),(1,(0,-1,-1,0,0,0)),(21,(0,-1,0,0,0,0)),(40,(0,0,-1,0,0,0)),(1207,(0,0,0,0,0,0)),(40,(0,0,1,0,0,0)),(21,(0,1,0,0,0,0)),(1,(0,1,1,0,0,0)),(1,(1,-1,0,0,-1,0)),(26,(1,0,0,0,-1,0))]
def typedRow389 : LPoly := [(1,(-1,0,-1,0,1,0)),(27,(-1,0,0,0,1,0)),(1,(-1,0,1,0,1,0)),(3,(-1,1,0,0,1,0)),(5,(0,-1,-1,0,0,0)),(20,(0,-1,0,0,0,0)),(55,(0,0,-1,0,0,0)),(601,(0,0,0,0,0,0)),(55,(0,0,1,0,0,0)),(20,(0,1,0,0,0,0)),(5,(0,1,1,0,0,0)),(3,(1,-1,0,0,-1,0)),(1,(1,0,-1,0,-1,0)),(27,(1,0,0,0,-1,0)),(1,(1,0,1,0,-1,0))]
def typedRow390 : LPoly := [(2,(-1,0,-1,0,1,0)),(7,(-1,0,0,0,1,0)),(2,(-1,0,1,0,1,0)),(1,(-1,1,0,0,1,0)),(1,(-1,1,1,0,1,0)),(5,(0,-1,-1,0,0,0)),(5,(0,-1,0,0,0,0)),(23,(0,0,-1,0,0,0)),(98,(0,0,0,0,0,0)),(23,(0,0,1,0,0,0)),(5,(0,1,0,0,0,0)),(5,(0,1,1,0,0,0)),(1,(1,-1,-1,0,-1,0)),(1,(1,-1,0,0,-1,0)),(2,(1,0,-1,0,-1,0)),(7,(1,0,0,0,-1,0)),(2,(1,0,1,0,-1,0))]
def SixDet16S4_4_5_6_7_8_9_10Val : UPoly := [(0,typedRow383),(1,typedRow384),(2,typedRow385),(3,typedRow386),(4,typedRow387),(5,typedRow388),(6,typedRow389),(7,typedRow390)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S4_4_5_6_7_8_9_10 : detFuel 7 SixDet16M [4, 5, 6, 7, 8, 9, 10] 4 = SixDet16S4_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet16M [5, 6, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [4, 6, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [4, 5, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet16M [4, 5, 6, 8, 9, 10] 5))) ([])))) = SixDet16S4_4_5_6_7_8_9_10Val
  rw [SixDet16S5_5_6_7_8_9_10, SixDet16S5_4_6_7_8_9_10, SixDet16S5_4_5_7_8_9_10, SixDet16S5_4_5_6_8_9_10]
  all_goals decide +kernel

def SixDet16S3_0_1_2_6_7_8_9_10Val : UPoly := [(3,[(-1,(0,0,0,1,0,1))]),(4,[(-13,(0,0,0,1,0,1))]),(5,[(-60,(0,0,0,1,0,1))]),(6,[(-1,(0,-1,0,1,0,1)),(-1,(0,0,-1,1,0,1)),(-119,(0,0,0,1,0,1)),(-1,(0,0,1,1,0,1)),(-1,(0,1,0,1,0,1))]),(7,[(-3,(0,-1,0,1,0,1)),(-5,(0,0,-1,1,0,1)),(-95,(0,0,0,1,0,1)),(-5,(0,0,1,1,0,1)),(-3,(0,1,0,1,0,1))]),(8,[(-1,(0,-1,-1,1,0,1)),(-1,(0,-1,0,1,0,1)),(-5,(0,0,-1,1,0,1)),(-21,(0,0,0,1,0,1)),(-5,(0,0,1,1,0,1)),(-1,(0,1,0,1,0,1)),(-1,(0,1,1,1,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S3_0_1_2_6_7_8_9_10 : detFuel 8 SixDet16M [0, 1, 2, 6, 7, 8, 9, 10] 3 = SixDet16S3_0_1_2_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet16M [0, 1, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet16M [0, 1, 2, 7, 8, 9, 10] 4))) ([])) = SixDet16S3_0_1_2_6_7_8_9_10Val
  rw [SixDet16S4_0_1_6_7_8_9_10, SixDet16S4_0_1_2_7_8_9_10]
  all_goals decide +kernel

def SixDet16S3_0_1_3_6_7_8_9_10Val : UPoly := [(2,[(-1,(0,0,0,1,0,1))]),(3,[(-15,(0,0,0,1,0,1))]),(4,[(-85,(0,0,0,1,0,1))]),(5,[(-1,(0,-1,0,1,0,1)),(-1,(0,0,-1,1,0,1)),(-229,(0,0,0,1,0,1)),(-1,(0,0,1,1,0,1)),(-1,(0,1,0,1,0,1))]),(6,[(-5,(0,-1,0,1,0,1)),(-7,(0,0,-1,1,0,1)),(-301,(0,0,0,1,0,1)),(-7,(0,0,1,1,0,1)),(-5,(0,1,0,1,0,1))]),(7,[(-1,(0,-1,-1,1,0,1)),(-7,(0,-1,0,1,0,1)),(-14,(0,0,-1,1,0,1)),(-174,(0,0,0,1,0,1)),(-14,(0,0,1,1,0,1)),(-7,(0,1,0,1,0,1)),(-1,(0,1,1,1,0,1))]),(8,[(-2,(0,-1,-1,1,0,1)),(-2,(0,-1,0,1,0,1)),(-8,(0,0,-1,1,0,1)),(-31,(0,0,0,1,0,1)),(-8,(0,0,1,1,0,1)),(-2,(0,1,0,1,0,1)),(-2,(0,1,1,1,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S3_0_1_3_6_7_8_9_10 : detFuel 8 SixDet16M [0, 1, 3, 6, 7, 8, 9, 10] 3 = SixDet16S3_0_1_3_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.diag 2) (detFuel 7 SixDet16M [0, 1, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet16M [0, 1, 3, 7, 8, 9, 10] 4))) ([])) = SixDet16S3_0_1_3_6_7_8_9_10Val
  rw [SixDet16S4_0_1_6_7_8_9_10, SixDet16S4_0_1_3_7_8_9_10]
  all_goals decide +kernel

def typedRow391 : LPoly := [(-1,(0,0,0,1,0,1))]
def typedRow392 : LPoly := [(-13,(0,0,0,1,0,1)),(1,(1,0,0,1,0,1))]
def typedRow393 : LPoly := [(-60,(0,0,0,1,0,1)),(9,(1,0,0,1,0,1))]
def typedRow394 : LPoly := [(-1,(0,-1,0,1,0,1)),(-1,(0,0,-1,1,0,1)),(-119,(0,0,0,1,0,1)),(-1,(0,0,1,1,0,1)),(-1,(0,1,0,1,0,1)),(25,(1,0,0,1,0,1)),(1,(1,1,0,1,0,1))]
def typedRow395 : LPoly := [(-3,(0,-1,0,1,0,1)),(-5,(0,0,-1,1,0,1)),(-95,(0,0,0,1,0,1)),(-5,(0,0,1,1,0,1)),(-3,(0,1,0,1,0,1)),(1,(1,0,-1,1,0,1)),(24,(1,0,0,1,0,1)),(1,(1,0,1,1,0,1)),(3,(1,1,0,1,0,1))]
def typedRow396 : LPoly := [(-1,(0,-1,-1,1,0,1)),(-1,(0,-1,0,1,0,1)),(-5,(0,0,-1,1,0,1)),(-21,(0,0,0,1,0,1)),(-5,(0,0,1,1,0,1)),(-1,(0,1,0,1,0,1)),(-1,(0,1,1,1,0,1)),(1,(1,0,-1,1,0,1)),(6,(1,0,0,1,0,1)),(1,(1,0,1,1,0,1)),(1,(1,1,0,1,0,1)),(1,(1,1,1,1,0,1))]
def SixDet16S3_0_1_4_6_7_8_9_10Val : UPoly := [(3,typedRow391),(4,typedRow392),(5,typedRow393),(6,typedRow394),(7,typedRow395),(8,typedRow396)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S3_0_1_4_6_7_8_9_10 : detFuel 8 SixDet16M [0, 1, 4, 6, 7, 8, 9, 10] 3 = SixDet16S3_0_1_4_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet16M [0, 1, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet16M [0, 1, 4, 7, 8, 9, 10] 4))) ([])) = SixDet16S3_0_1_4_6_7_8_9_10Val
  rw [SixDet16S4_0_1_6_7_8_9_10, SixDet16S4_0_1_4_7_8_9_10]
  all_goals decide +kernel

def typedRow397 : LPoly := [(-1,(0,0,0,0,0,1))]
def typedRow398 : LPoly := [(-14,(0,0,0,0,0,1))]
def typedRow399 : LPoly := [(-1,(-1,0,0,0,0,1)),(-72,(0,0,0,0,0,1))]
def typedRow400 : LPoly := [(-9,(-1,0,0,0,0,1)),(-1,(0,-1,0,0,0,1)),(-1,(0,0,-1,0,0,1)),(-169,(0,0,0,0,0,1)),(-1,(0,0,1,0,0,1)),(-1,(0,1,0,0,0,1))]
def typedRow401 : LPoly := [(-1,(-1,-1,0,0,0,1)),(-25,(-1,0,0,0,0,1)),(-4,(0,-1,0,0,0,1)),(-6,(0,0,-1,0,0,1)),(-182,(0,0,0,0,0,1)),(-6,(0,0,1,0,0,1)),(-4,(0,1,0,0,0,1))]
def typedRow402 : LPoly := [(-3,(-1,-1,0,0,0,1)),(-1,(-1,0,-1,0,0,1)),(-24,(-1,0,0,0,0,1)),(-1,(-1,0,1,0,0,1)),(-1,(0,-1,-1,0,0,1)),(-4,(0,-1,0,0,0,1)),(-9,(0,0,-1,0,0,1)),(-79,(0,0,0,0,0,1)),(-9,(0,0,1,0,0,1)),(-4,(0,1,0,0,0,1)),(-1,(0,1,1,0,0,1))]
def typedRow403 : LPoly := [(-1,(-1,-1,-1,0,0,1)),(-1,(-1,-1,0,0,0,1)),(-1,(-1,0,-1,0,0,1)),(-6,(-1,0,0,0,0,1)),(-1,(-1,0,1,0,0,1)),(-1,(0,-1,-1,0,0,1)),(-1,(0,-1,0,0,0,1)),(-3,(0,0,-1,0,0,1)),(-10,(0,0,0,0,0,1)),(-3,(0,0,1,0,0,1)),(-1,(0,1,0,0,0,1)),(-1,(0,1,1,0,0,1))]
def SixDet16S3_0_2_3_6_7_8_9_10Val : UPoly := [(2,typedRow397),(3,typedRow398),(4,typedRow399),(5,typedRow400),(6,typedRow401),(7,typedRow402),(8,typedRow403)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S3_0_2_3_6_7_8_9_10 : detFuel 8 SixDet16M [0, 2, 3, 6, 7, 8, 9, 10] 3 = SixDet16S3_0_2_3_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet16M [0, 3, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.diag 2) (detFuel 7 SixDet16M [0, 2, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet16M [0, 2, 3, 7, 8, 9, 10] 4))) ([]))) = SixDet16S3_0_2_3_6_7_8_9_10Val
  rw [SixDet16S4_0_3_6_7_8_9_10, SixDet16S4_0_2_6_7_8_9_10, SixDet16S4_0_2_3_7_8_9_10]
  all_goals decide +kernel

def typedRow404 : LPoly := [(1,(0,0,0,0,0,1))]
def typedRow405 : LPoly := [(15,(0,0,0,0,0,1))]
def typedRow406 : LPoly := [(84,(0,0,0,0,0,1)),(1,(1,0,0,0,0,1))]
def typedRow407 : LPoly := [(1,(0,-1,0,0,0,1)),(1,(0,0,-1,0,0,1)),(221,(0,0,0,0,0,1)),(1,(0,0,1,0,0,1)),(1,(0,1,0,0,0,1)),(9,(1,0,0,0,0,1))]
def typedRow408 : LPoly := [(4,(0,-1,0,0,0,1)),(7,(0,0,-1,0,0,1)),(282,(0,0,0,0,0,1)),(7,(0,0,1,0,0,1)),(4,(0,1,0,0,0,1)),(25,(1,0,0,0,0,1)),(1,(1,1,0,0,0,1))]
def typedRow409 : LPoly := [(1,(0,-1,-1,0,0,1)),(4,(0,-1,0,0,0,1)),(13,(0,0,-1,0,0,1)),(160,(0,0,0,0,0,1)),(13,(0,0,1,0,0,1)),(4,(0,1,0,0,0,1)),(1,(0,1,1,0,0,1)),(1,(1,0,-1,0,0,1)),(24,(1,0,0,0,0,1)),(1,(1,0,1,0,0,1)),(3,(1,1,0,0,0,1))]
def typedRow410 : LPoly := [(1,(0,-1,-1,0,0,1)),(1,(0,-1,0,0,0,1)),(7,(0,0,-1,0,0,1)),(29,(0,0,0,0,0,1)),(7,(0,0,1,0,0,1)),(1,(0,1,0,0,0,1)),(1,(0,1,1,0,0,1)),(1,(1,0,-1,0,0,1)),(6,(1,0,0,0,0,1)),(1,(1,0,1,0,0,1)),(1,(1,1,0,0,0,1)),(1,(1,1,1,0,0,1))]
def SixDet16S3_0_2_4_6_7_8_9_10Val : UPoly := [(2,typedRow404),(3,typedRow405),(4,typedRow406),(5,typedRow407),(6,typedRow408),(7,typedRow409),(8,typedRow410)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S3_0_2_4_6_7_8_9_10 : detFuel 8 SixDet16M [0, 2, 4, 6, 7, 8, 9, 10] 3 = SixDet16S3_0_2_4_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet16M [0, 4, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet16M [0, 2, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet16M [0, 2, 4, 7, 8, 9, 10] 4))) ([]))) = SixDet16S3_0_2_4_6_7_8_9_10Val
  rw [SixDet16S4_0_4_6_7_8_9_10, SixDet16S4_0_2_6_7_8_9_10, SixDet16S4_0_2_4_7_8_9_10]
  all_goals decide +kernel

def typedRow411 : LPoly := [(1,(0,0,0,0,0,1))]
def typedRow412 : LPoly := [(-1,(-1,0,0,0,1,1)),(13,(0,0,0,0,0,1))]
def typedRow413 : LPoly := [(-9,(-1,0,0,0,1,1)),(60,(0,0,0,0,0,1)),(-1,(0,0,0,0,1,1))]
def typedRow414 : LPoly := [(-26,(-1,0,0,0,1,1)),(-1,(-1,1,0,0,1,1)),(1,(0,-1,0,0,0,1)),(1,(0,0,-1,0,0,1)),(119,(0,0,0,0,0,1)),(-7,(0,0,0,0,1,1)),(1,(0,0,1,0,0,1)),(1,(0,1,0,0,0,1)),(1,(0,1,0,0,1,1))]
def typedRow415 : LPoly := [(-1,(-1,0,-1,0,1,1)),(-27,(-1,0,0,0,1,1)),(-1,(-1,0,1,0,1,1)),(-3,(-1,1,0,0,1,1)),(3,(0,-1,0,0,0,1)),(5,(0,0,-1,0,0,1)),(95,(0,0,0,0,0,1)),(-13,(0,0,0,0,1,1)),(5,(0,0,1,0,0,1)),(3,(0,1,0,0,0,1)),(3,(0,1,0,0,1,1))]
def typedRow416 : LPoly := [(-2,(-1,0,-1,0,1,1)),(-7,(-1,0,0,0,1,1)),(-2,(-1,0,1,0,1,1)),(-1,(-1,1,0,0,1,1)),(-1,(-1,1,1,0,1,1)),(1,(0,-1,-1,0,0,1)),(1,(0,-1,0,0,0,1)),(5,(0,0,-1,0,0,1)),(-1,(0,0,-1,0,1,1)),(21,(0,0,0,0,0,1)),(-5,(0,0,0,0,1,1)),(5,(0,0,1,0,0,1)),(-1,(0,0,1,0,1,1)),(1,(0,1,0,0,0,1)),(1,(0,1,0,0,1,1)),(1,(0,1,1,0,0,1)),(1,(0,1,1,0,1,1))]
def SixDet16S3_0_2_5_6_7_8_9_10Val : UPoly := [(3,typedRow411),(4,typedRow412),(5,typedRow413),(6,typedRow414),(7,typedRow415),(8,typedRow416)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S3_0_2_5_6_7_8_9_10 : detFuel 8 SixDet16M [0, 2, 5, 6, 7, 8, 9, 10] 3 = SixDet16S3_0_2_5_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet16M [0, 5, 6, 7, 8, 9, 10] 4))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet16M [0, 2, 5, 7, 8, 9, 10] 4))) ([])) = SixDet16S3_0_2_5_6_7_8_9_10Val
  rw [SixDet16S4_0_5_6_7_8_9_10, SixDet16S4_0_2_5_7_8_9_10]
  all_goals decide +kernel

def typedRow417 : LPoly := [(1,(0,0,0,0,0,1))]
def typedRow418 : LPoly := [(18,(0,0,0,0,0,1))]
def typedRow419 : LPoly := [(127,(0,0,0,0,0,1))]
def typedRow420 : LPoly := [(1,(-1,0,0,0,0,1)),(1,(0,-1,0,0,0,1)),(1,(0,0,-1,0,0,1)),(449,(0,0,0,0,0,1)),(1,(0,0,1,0,0,1)),(1,(0,1,0,0,0,1)),(1,(1,0,0,0,0,1))]
def typedRow421 : LPoly := [(9,(-1,0,0,0,0,1)),(7,(0,-1,0,0,0,1)),(10,(0,0,-1,0,0,1)),(842,(0,0,0,0,0,1)),(10,(0,0,1,0,0,1)),(7,(0,1,0,0,0,1)),(9,(1,0,0,0,0,1))]
def typedRow422 : LPoly := [(1,(-1,-1,0,0,0,1)),(25,(-1,0,0,0,0,1)),(1,(0,-1,-1,0,0,1)),(16,(0,-1,0,0,0,1)),(32,(0,0,-1,0,0,1)),(812,(0,0,0,0,0,1)),(32,(0,0,1,0,0,1)),(16,(0,1,0,0,0,1)),(1,(0,1,1,0,0,1)),(25,(1,0,0,0,0,1)),(1,(1,1,0,0,0,1))]
def typedRow423 : LPoly := [(3,(-1,-1,0,0,0,1)),(1,(-1,0,-1,0,0,1)),(24,(-1,0,0,0,0,1)),(1,(-1,0,1,0,0,1)),(4,(0,-1,-1,0,0,1)),(13,(0,-1,0,0,0,1)),(38,(0,0,-1,0,0,1)),(356,(0,0,0,0,0,1)),(38,(0,0,1,0,0,1)),(13,(0,1,0,0,0,1)),(4,(0,1,1,0,0,1)),(1,(1,0,-1,0,0,1)),(24,(1,0,0,0,0,1)),(1,(1,0,1,0,0,1)),(3,(1,1,0,0,0,1))]
def typedRow424 : LPoly := [(1,(-1,-1,-1,0,0,1)),(1,(-1,-1,0,0,0,1)),(1,(-1,0,-1,0,0,1)),(6,(-1,0,0,0,0,1)),(1,(-1,0,1,0,0,1)),(3,(0,-1,-1,0,0,1)),(3,(0,-1,0,0,0,1)),(14,(0,0,-1,0,0,1)),(51,(0,0,0,0,0,1)),(14,(0,0,1,0,0,1)),(3,(0,1,0,0,0,1)),(3,(0,1,1,0,0,1)),(1,(1,0,-1,0,0,1)),(6,(1,0,0,0,0,1)),(1,(1,0,1,0,0,1)),(1,(1,1,0,0,0,1)),(1,(1,1,1,0,0,1))]
def SixDet16S3_0_3_4_6_7_8_9_10Val : UPoly := [(1,typedRow417),(2,typedRow418),(3,typedRow419),(4,typedRow420),(5,typedRow421),(6,typedRow422),(7,typedRow423),(8,typedRow424)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S3_0_3_4_6_7_8_9_10 : detFuel 8 SixDet16M [0, 3, 4, 6, 7, 8, 9, 10] 3 = SixDet16S3_0_3_4_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 2) (detFuel 7 SixDet16M [0, 4, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet16M [0, 3, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet16M [0, 3, 4, 7, 8, 9, 10] 4))) ([]))) = SixDet16S3_0_3_4_6_7_8_9_10Val
  rw [SixDet16S4_0_4_6_7_8_9_10, SixDet16S4_0_3_6_7_8_9_10, SixDet16S4_0_3_4_7_8_9_10]
  all_goals decide +kernel

def typedRow425 : LPoly := [(1,(0,0,0,0,0,1))]
def typedRow426 : LPoly := [(-1,(-1,0,0,0,1,1)),(15,(0,0,0,0,0,1))]
def typedRow427 : LPoly := [(-11,(-1,0,0,0,1,1)),(85,(0,0,0,0,0,1))]
def typedRow428 : LPoly := [(-43,(-1,0,0,0,1,1)),(-1,(-1,1,0,0,1,1)),(1,(0,-1,0,0,0,1)),(1,(0,0,-1,0,0,1)),(229,(0,0,0,0,0,1)),(-1,(0,0,0,0,1,1)),(1,(0,0,1,0,0,1)),(1,(0,1,0,0,0,1))]
def typedRow429 : LPoly := [(-1,(-1,0,-1,0,1,1)),(-72,(-1,0,0,0,1,1)),(-1,(-1,0,1,0,1,1)),(-5,(-1,1,0,0,1,1)),(5,(0,-1,0,0,0,1)),(7,(0,0,-1,0,0,1)),(301,(0,0,0,0,0,1)),(-7,(0,0,0,0,1,1)),(7,(0,0,1,0,0,1)),(5,(0,1,0,0,0,1)),(1,(0,1,0,0,1,1))]
def typedRow430 : LPoly := [(-4,(-1,0,-1,0,1,1)),(-48,(-1,0,0,0,1,1)),(-4,(-1,0,1,0,1,1)),(-7,(-1,1,0,0,1,1)),(-1,(-1,1,1,0,1,1)),(1,(0,-1,-1,0,0,1)),(7,(0,-1,0,0,0,1)),(14,(0,0,-1,0,0,1)),(174,(0,0,0,0,0,1)),(-13,(0,0,0,0,1,1)),(14,(0,0,1,0,0,1)),(7,(0,1,0,0,0,1)),(3,(0,1,0,0,1,1)),(1,(0,1,1,0,0,1))]
def typedRow431 : LPoly := [(-3,(-1,0,-1,0,1,1)),(-9,(-1,0,0,0,1,1)),(-3,(-1,0,1,0,1,1)),(-2,(-1,1,0,0,1,1)),(-2,(-1,1,1,0,1,1)),(2,(0,-1,-1,0,0,1)),(2,(0,-1,0,0,0,1)),(8,(0,0,-1,0,0,1)),(-1,(0,0,-1,0,1,1)),(31,(0,0,0,0,0,1)),(-5,(0,0,0,0,1,1)),(8,(0,0,1,0,0,1)),(-1,(0,0,1,0,1,1)),(2,(0,1,0,0,0,1)),(1,(0,1,0,0,1,1)),(2,(0,1,1,0,0,1)),(1,(0,1,1,0,1,1))]
def SixDet16S3_0_3_5_6_7_8_9_10Val : UPoly := [(2,typedRow425),(3,typedRow426),(4,typedRow427),(5,typedRow428),(6,typedRow429),(7,typedRow430),(8,typedRow431)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S3_0_3_5_6_7_8_9_10 : detFuel 8 SixDet16M [0, 3, 5, 6, 7, 8, 9, 10] 3 = SixDet16S3_0_3_5_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 2) (detFuel 7 SixDet16M [0, 5, 6, 7, 8, 9, 10] 4))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet16M [0, 3, 5, 7, 8, 9, 10] 4))) ([])) = SixDet16S3_0_3_5_6_7_8_9_10Val
  rw [SixDet16S4_0_5_6_7_8_9_10, SixDet16S4_0_3_5_7_8_9_10]
  all_goals decide +kernel

def typedRow432 : LPoly := [(1,(0,0,0,0,0,1))]
def typedRow433 : LPoly := [(-1,(-1,0,0,0,1,1)),(13,(0,0,0,0,0,1)),(-1,(0,0,0,0,1,1)),(-1,(1,0,0,0,0,1))]
def typedRow434 : LPoly := [(-9,(-1,0,0,0,1,1)),(60,(0,0,0,0,0,1)),(-9,(0,0,0,0,1,1)),(1,(0,1,0,0,1,1)),(-9,(1,0,0,0,0,1))]
def typedRow435 : LPoly := [(-26,(-1,0,0,0,1,1)),(-1,(-1,1,0,0,1,1)),(1,(0,-1,0,0,0,1)),(1,(0,0,-1,0,0,1)),(119,(0,0,0,0,0,1)),(-27,(0,0,0,0,1,1)),(1,(0,0,1,0,0,1)),(1,(0,1,0,0,0,1)),(6,(0,1,0,0,1,1)),(-25,(1,0,0,0,0,1)),(-1,(1,1,0,0,0,1))]
def typedRow436 : LPoly := [(-1,(-1,0,-1,0,1,1)),(-27,(-1,0,0,0,1,1)),(-1,(-1,0,1,0,1,1)),(-3,(-1,1,0,0,1,1)),(3,(0,-1,0,0,0,1)),(5,(0,0,-1,0,0,1)),(-1,(0,0,-1,0,1,1)),(95,(0,0,0,0,0,1)),(-31,(0,0,0,0,1,1)),(5,(0,0,1,0,0,1)),(-1,(0,0,1,0,1,1)),(3,(0,1,0,0,0,1)),(10,(0,1,0,0,1,1)),(1,(0,1,1,0,1,1)),(-1,(1,0,-1,0,0,1)),(-24,(1,0,0,0,0,1)),(-1,(1,0,1,0,0,1)),(-3,(1,1,0,0,0,1))]
def typedRow437 : LPoly := [(-2,(-1,0,-1,0,1,1)),(-7,(-1,0,0,0,1,1)),(-2,(-1,0,1,0,1,1)),(-1,(-1,1,0,0,1,1)),(-1,(-1,1,1,0,1,1)),(1,(0,-1,-1,0,0,1)),(1,(0,-1,0,0,0,1)),(5,(0,0,-1,0,0,1)),(-2,(0,0,-1,0,1,1)),(21,(0,0,0,0,0,1)),(-10,(0,0,0,0,1,1)),(5,(0,0,1,0,0,1)),(-2,(0,0,1,0,1,1)),(1,(0,1,0,0,0,1)),(3,(0,1,0,0,1,1)),(1,(0,1,1,0,0,1)),(3,(0,1,1,0,1,1)),(-1,(1,0,-1,0,0,1)),(-6,(1,0,0,0,0,1)),(-1,(1,0,1,0,0,1))]
def typedRow438 : LPoly := [(-1,(1,1,0,0,0,1)),(-1,(1,1,1,0,0,1))]
def typedRow439 : LPoly := (typedRow437++typedRow438)
def SixDet16S3_0_4_5_6_7_8_9_10Val : UPoly := [(3,typedRow432),(4,typedRow433),(5,typedRow434),(6,typedRow435),(7,typedRow436),(8,typedRow439)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S3_0_4_5_6_7_8_9_10 : detFuel 8 SixDet16M [0, 4, 5, 6, 7, 8, 9, 10] 3 = SixDet16S3_0_4_5_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet16M [0, 5, 6, 7, 8, 9, 10] 4))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet16M [0, 4, 5, 7, 8, 9, 10] 4))) ([])) = SixDet16S3_0_4_5_6_7_8_9_10Val
  rw [SixDet16S4_0_5_6_7_8_9_10, SixDet16S4_0_4_5_7_8_9_10]
  all_goals decide +kernel

def typedRow440 : LPoly := [(-1,(0,0,0,1,0,0))]
def typedRow441 : LPoly := [(-14,(0,0,0,1,0,0))]
def typedRow442 : LPoly := [(-1,(-1,0,0,1,0,0)),(-72,(0,0,0,1,0,0))]
def typedRow443 : LPoly := [(-9,(-1,0,0,1,0,0)),(-1,(0,-1,0,1,0,0)),(-1,(0,0,-1,1,0,0)),(-1,(0,0,0,1,-1,0)),(-169,(0,0,0,1,0,0)),(-1,(0,0,1,1,0,0)),(-1,(0,1,0,1,0,0))]
def typedRow444 : LPoly := [(-1,(-1,-1,0,1,0,0)),(-25,(-1,0,0,1,0,0)),(1,(0,-1,0,1,-1,0)),(-4,(0,-1,0,1,0,0)),(-6,(0,0,-1,1,0,0)),(-7,(0,0,0,1,-1,0)),(-182,(0,0,0,1,0,0)),(-6,(0,0,1,1,0,0)),(-4,(0,1,0,1,0,0))]
def typedRow445 : LPoly := [(-3,(-1,-1,0,1,0,0)),(-1,(-1,0,-1,1,0,0)),(-24,(-1,0,0,1,0,0)),(-1,(-1,0,1,1,0,0)),(-1,(0,-1,-1,1,0,0)),(3,(0,-1,0,1,-1,0)),(-4,(0,-1,0,1,0,0)),(-9,(0,0,-1,1,0,0)),(-13,(0,0,0,1,-1,0)),(-79,(0,0,0,1,0,0)),(-9,(0,0,1,1,0,0)),(-4,(0,1,0,1,0,0)),(-1,(0,1,1,1,0,0))]
def typedRow446 : LPoly := [(-1,(-1,-1,-1,1,0,0)),(-1,(-1,-1,0,1,0,0)),(-1,(-1,0,-1,1,0,0)),(-6,(-1,0,0,1,0,0)),(-1,(-1,0,1,1,0,0)),(1,(0,-1,-1,1,-1,0)),(-1,(0,-1,-1,1,0,0)),(1,(0,-1,0,1,-1,0)),(-1,(0,-1,0,1,0,0)),(-1,(0,0,-1,1,-1,0)),(-3,(0,0,-1,1,0,0)),(-5,(0,0,0,1,-1,0)),(-10,(0,0,0,1,0,0)),(-1,(0,0,1,1,-1,0)),(-3,(0,0,1,1,0,0)),(-1,(0,1,0,1,0,0)),(-1,(0,1,1,1,0,0))]
def SixDet16S3_1_2_3_6_7_8_9_10Val : UPoly := [(2,typedRow440),(3,typedRow441),(4,typedRow442),(5,typedRow443),(6,typedRow444),(7,typedRow445),(8,typedRow446)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S3_1_2_3_6_7_8_9_10 : detFuel 8 SixDet16M [1, 2, 3, 6, 7, 8, 9, 10] 3 = SixDet16S3_1_2_3_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet16M [1, 3, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.diag 2) (detFuel 7 SixDet16M [1, 2, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet16M [1, 2, 3, 7, 8, 9, 10] 4))) ([]))) = SixDet16S3_1_2_3_6_7_8_9_10Val
  rw [SixDet16S4_1_3_6_7_8_9_10, SixDet16S4_1_2_6_7_8_9_10, SixDet16S4_1_2_3_7_8_9_10]
  all_goals decide +kernel

def typedRow447 : LPoly := [(1,(0,0,0,1,0,0))]
def typedRow448 : LPoly := [(14,(0,0,0,1,0,0))]
def typedRow449 : LPoly := [(71,(0,0,0,1,0,0)),(1,(1,0,0,1,-1,0)),(1,(1,0,0,1,0,0))]
def typedRow450 : LPoly := [(1,(0,-1,0,1,0,0)),(1,(0,0,-1,1,0,0)),(161,(0,0,0,1,0,0)),(1,(0,0,1,1,0,0)),(1,(0,1,0,1,0,0)),(9,(1,0,0,1,-1,0)),(9,(1,0,0,1,0,0))]
def typedRow451 : LPoly := [(3,(0,-1,0,1,0,0)),(6,(0,0,-1,1,0,0)),(163,(0,0,0,1,0,0)),(6,(0,0,1,1,0,0)),(3,(0,1,0,1,0,0)),(1,(1,-1,0,1,-1,0)),(26,(1,0,0,1,-1,0)),(25,(1,0,0,1,0,0)),(1,(1,1,0,1,0,0))]
def typedRow452 : LPoly := [(1,(0,-1,-1,1,0,0)),(1,(0,-1,0,1,0,0)),(8,(0,0,-1,1,0,0)),(65,(0,0,0,1,0,0)),(8,(0,0,1,1,0,0)),(1,(0,1,0,1,0,0)),(1,(0,1,1,1,0,0)),(3,(1,-1,0,1,-1,0)),(1,(1,0,-1,1,-1,0)),(1,(1,0,-1,1,0,0)),(27,(1,0,0,1,-1,0)),(24,(1,0,0,1,0,0)),(1,(1,0,1,1,-1,0)),(1,(1,0,1,1,0,0)),(3,(1,1,0,1,0,0))]
def typedRow453 : LPoly := [(2,(0,0,-1,1,0,0)),(8,(0,0,0,1,0,0)),(2,(0,0,1,1,0,0)),(1,(1,-1,-1,1,-1,0)),(1,(1,-1,0,1,-1,0)),(2,(1,0,-1,1,-1,0)),(1,(1,0,-1,1,0,0)),(7,(1,0,0,1,-1,0)),(6,(1,0,0,1,0,0)),(2,(1,0,1,1,-1,0)),(1,(1,0,1,1,0,0)),(1,(1,1,0,1,0,0)),(1,(1,1,1,1,0,0))]
def SixDet16S3_1_2_4_6_7_8_9_10Val : UPoly := [(2,typedRow447),(3,typedRow448),(4,typedRow449),(5,typedRow450),(6,typedRow451),(7,typedRow452),(8,typedRow453)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S3_1_2_4_6_7_8_9_10 : detFuel 8 SixDet16M [1, 2, 4, 6, 7, 8, 9, 10] 3 = SixDet16S3_1_2_4_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet16M [1, 4, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet16M [1, 2, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet16M [1, 2, 4, 7, 8, 9, 10] 4))) ([]))) = SixDet16S3_1_2_4_6_7_8_9_10Val
  rw [SixDet16S4_1_4_6_7_8_9_10, SixDet16S4_1_2_6_7_8_9_10, SixDet16S4_1_2_4_7_8_9_10]
  all_goals decide +kernel

def typedRow454 : LPoly := [(-1,(0,0,0,1,0,0))]
def typedRow455 : LPoly := [(-15,(0,0,0,1,0,0))]
def typedRow456 : LPoly := [(-1,(-1,0,0,1,1,0)),(-85,(0,0,0,1,0,0))]
def typedRow457 : LPoly := [(-9,(-1,0,0,1,1,0)),(-1,(0,-1,0,1,0,0)),(-1,(0,0,-1,1,0,0)),(-229,(0,0,0,1,0,0)),(-1,(0,0,0,1,1,0)),(-1,(0,0,1,1,0,0)),(-1,(0,1,0,1,0,0))]
def typedRow458 : LPoly := [(-26,(-1,0,0,1,1,0)),(-1,(-1,1,0,1,1,0)),(-5,(0,-1,0,1,0,0)),(-7,(0,0,-1,1,0,0)),(-300,(0,0,0,1,0,0)),(-7,(0,0,0,1,1,0)),(-7,(0,0,1,1,0,0)),(-5,(0,1,0,1,0,0)),(1,(0,1,0,1,1,0))]
def typedRow459 : LPoly := [(-1,(-1,0,-1,1,1,0)),(-27,(-1,0,0,1,1,0)),(-1,(-1,0,1,1,1,0)),(-3,(-1,1,0,1,1,0)),(-1,(0,-1,-1,1,0,0)),(-7,(0,-1,0,1,0,0)),(-14,(0,0,-1,1,0,0)),(-171,(0,0,0,1,0,0)),(-13,(0,0,0,1,1,0)),(-14,(0,0,1,1,0,0)),(-7,(0,1,0,1,0,0)),(3,(0,1,0,1,1,0)),(-1,(0,1,1,1,0,0))]
def typedRow460 : LPoly := [(-2,(-1,0,-1,1,1,0)),(-7,(-1,0,0,1,1,0)),(-2,(-1,0,1,1,1,0)),(-1,(-1,1,0,1,1,0)),(-1,(-1,1,1,1,1,0)),(-2,(0,-1,-1,1,0,0)),(-2,(0,-1,0,1,0,0)),(-7,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,1,0)),(-30,(0,0,0,1,0,0)),(-5,(0,0,0,1,1,0)),(-7,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(-2,(0,1,0,1,0,0)),(1,(0,1,0,1,1,0)),(-2,(0,1,1,1,0,0)),(1,(0,1,1,1,1,0))]
def SixDet16S3_1_2_5_6_7_8_9_10Val : UPoly := [(2,typedRow454),(3,typedRow455),(4,typedRow456),(5,typedRow457),(6,typedRow458),(7,typedRow459),(8,typedRow460)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S3_1_2_5_6_7_8_9_10 : detFuel 8 SixDet16M [1, 2, 5, 6, 7, 8, 9, 10] 3 = SixDet16S3_1_2_5_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet16M [1, 5, 6, 7, 8, 9, 10] 4))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet16M [1, 2, 5, 7, 8, 9, 10] 4))) ([])) = SixDet16S3_1_2_5_6_7_8_9_10Val
  rw [SixDet16S4_1_5_6_7_8_9_10, SixDet16S4_1_2_5_7_8_9_10]
  all_goals decide +kernel

def typedRow461 : LPoly := [(1,(0,0,0,1,0,0))]
def typedRow462 : LPoly := [(17,(0,0,0,1,0,0))]
def typedRow463 : LPoly := [(112,(0,0,0,1,0,0)),(1,(1,0,0,1,-1,0))]
def typedRow464 : LPoly := [(1,(-1,0,0,1,0,0)),(1,(0,-1,0,1,0,0)),(1,(0,0,-1,1,0,0)),(364,(0,0,0,1,0,0)),(1,(0,0,1,1,0,0)),(1,(0,1,0,1,0,0)),(11,(1,0,0,1,-1,0)),(1,(1,0,0,1,0,0))]
def typedRow465 : LPoly := [(9,(-1,0,0,1,0,0)),(6,(0,-1,0,1,0,0)),(9,(0,0,-1,1,0,0)),(1,(0,0,0,1,-1,0)),(613,(0,0,0,1,0,0)),(9,(0,0,1,1,0,0)),(6,(0,1,0,1,0,0)),(1,(1,-1,0,1,-1,0)),(43,(1,0,0,1,-1,0)),(9,(1,0,0,1,0,0))]
def typedRow466 : LPoly := [(1,(-1,-1,0,1,0,0)),(25,(-1,0,0,1,0,0)),(1,(0,-1,-1,1,0,0)),(-1,(0,-1,0,1,-1,0)),(11,(0,-1,0,1,0,0)),(25,(0,0,-1,1,0,0)),(7,(0,0,0,1,-1,0)),(511,(0,0,0,1,0,0)),(25,(0,0,1,1,0,0)),(11,(0,1,0,1,0,0)),(1,(0,1,1,1,0,0)),(5,(1,-1,0,1,-1,0)),(1,(1,0,-1,1,-1,0)),(72,(1,0,0,1,-1,0)),(25,(1,0,0,1,0,0)),(1,(1,0,1,1,-1,0)),(1,(1,1,0,1,0,0))]
def typedRow467 : LPoly := [(3,(-1,-1,0,1,0,0)),(1,(-1,0,-1,1,0,0)),(24,(-1,0,0,1,0,0)),(1,(-1,0,1,1,0,0)),(3,(0,-1,-1,1,0,0)),(-3,(0,-1,0,1,-1,0)),(6,(0,-1,0,1,0,0)),(24,(0,0,-1,1,0,0)),(13,(0,0,0,1,-1,0)),(182,(0,0,0,1,0,0)),(24,(0,0,1,1,0,0)),(6,(0,1,0,1,0,0)),(3,(0,1,1,1,0,0)),(1,(1,-1,-1,1,-1,0)),(7,(1,-1,0,1,-1,0)),(4,(1,0,-1,1,-1,0)),(1,(1,0,-1,1,0,0)),(48,(1,0,0,1,-1,0)),(24,(1,0,0,1,0,0)),(4,(1,0,1,1,-1,0))]
def typedRow468 : LPoly := [(1,(1,0,1,1,0,0)),(3,(1,1,0,1,0,0))]
def typedRow469 : LPoly := (typedRow467++typedRow468)
def typedRow470 : LPoly := [(1,(-1,-1,-1,1,0,0)),(1,(-1,-1,0,1,0,0)),(1,(-1,0,-1,1,0,0)),(6,(-1,0,0,1,0,0)),(1,(-1,0,1,1,0,0)),(-1,(0,-1,-1,1,-1,0)),(1,(0,-1,-1,1,0,0)),(-1,(0,-1,0,1,-1,0)),(1,(0,-1,0,1,0,0)),(1,(0,0,-1,1,-1,0)),(6,(0,0,-1,1,0,0)),(5,(0,0,0,1,-1,0)),(20,(0,0,0,1,0,0)),(1,(0,0,1,1,-1,0)),(6,(0,0,1,1,0,0)),(1,(0,1,0,1,0,0)),(1,(0,1,1,1,0,0)),(2,(1,-1,-1,1,-1,0)),(2,(1,-1,0,1,-1,0)),(3,(1,0,-1,1,-1,0))]
def typedRow471 : LPoly := [(1,(1,0,-1,1,0,0)),(9,(1,0,0,1,-1,0)),(6,(1,0,0,1,0,0)),(3,(1,0,1,1,-1,0)),(1,(1,0,1,1,0,0)),(1,(1,1,0,1,0,0)),(1,(1,1,1,1,0,0))]
def typedRow472 : LPoly := (typedRow470++typedRow471)
def SixDet16S3_1_3_4_6_7_8_9_10Val : UPoly := [(1,typedRow461),(2,typedRow462),(3,typedRow463),(4,typedRow464),(5,typedRow465),(6,typedRow466),(7,typedRow469),(8,typedRow472)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S3_1_3_4_6_7_8_9_10 : detFuel 8 SixDet16M [1, 3, 4, 6, 7, 8, 9, 10] 3 = SixDet16S3_1_3_4_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 2) (detFuel 7 SixDet16M [1, 4, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet16M [1, 3, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet16M [1, 3, 4, 7, 8, 9, 10] 4))) ([]))) = SixDet16S3_1_3_4_6_7_8_9_10Val
  rw [SixDet16S4_1_4_6_7_8_9_10, SixDet16S4_1_3_6_7_8_9_10, SixDet16S4_1_3_4_7_8_9_10]
  all_goals decide +kernel

def typedRow473 : LPoly := [(-1,(0,0,0,1,0,0))]
def typedRow474 : LPoly := [(-17,(0,0,0,1,0,0))]
def typedRow475 : LPoly := [(-1,(-1,0,0,1,1,0)),(-114,(0,0,0,1,0,0))]
def typedRow476 : LPoly := [(-11,(-1,0,0,1,1,0)),(-1,(0,-1,0,1,0,0)),(-1,(0,0,-1,1,0,0)),(-387,(0,0,0,1,0,0)),(-1,(0,0,1,1,0,0)),(-1,(0,1,0,1,0,0))]
def typedRow477 : LPoly := [(-43,(-1,0,0,1,1,0)),(-1,(-1,1,0,1,1,0)),(-7,(0,-1,0,1,0,0)),(-9,(0,0,-1,1,0,0)),(-707,(0,0,0,1,0,0)),(-1,(0,0,0,1,1,0)),(-9,(0,0,1,1,0,0)),(-7,(0,1,0,1,0,0))]
def typedRow478 : LPoly := [(-1,(-1,0,-1,1,1,0)),(-72,(-1,0,0,1,1,0)),(-1,(-1,0,1,1,1,0)),(-5,(-1,1,0,1,1,0)),(-1,(0,-1,-1,1,0,0)),(-17,(0,-1,0,1,0,0)),(-27,(0,0,-1,1,0,0)),(-677,(0,0,0,1,0,0)),(-7,(0,0,0,1,1,0)),(-27,(0,0,1,1,0,0)),(-17,(0,1,0,1,0,0)),(1,(0,1,0,1,1,0)),(-1,(0,1,1,1,0,0))]
def typedRow479 : LPoly := [(-4,(-1,0,-1,1,1,0)),(-48,(-1,0,0,1,1,0)),(-4,(-1,0,1,1,1,0)),(-7,(-1,1,0,1,1,0)),(-1,(-1,1,1,1,1,0)),(-4,(0,-1,-1,1,0,0)),(-16,(0,-1,0,1,0,0)),(-31,(0,0,-1,1,0,0)),(-300,(0,0,0,1,0,0)),(-13,(0,0,0,1,1,0)),(-31,(0,0,1,1,0,0)),(-16,(0,1,0,1,0,0)),(3,(0,1,0,1,1,0)),(-4,(0,1,1,1,0,0))]
def typedRow480 : LPoly := [(-3,(-1,0,-1,1,1,0)),(-9,(-1,0,0,1,1,0)),(-3,(-1,0,1,1,1,0)),(-2,(-1,1,0,1,1,0)),(-2,(-1,1,1,1,1,0)),(-4,(0,-1,-1,1,0,0)),(-4,(0,-1,0,1,0,0)),(-11,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,1,0)),(-43,(0,0,0,1,0,0)),(-5,(0,0,0,1,1,0)),(-11,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(-4,(0,1,0,1,0,0)),(1,(0,1,0,1,1,0)),(-4,(0,1,1,1,0,0)),(1,(0,1,1,1,1,0))]
def SixDet16S3_1_3_5_6_7_8_9_10Val : UPoly := [(1,typedRow473),(2,typedRow474),(3,typedRow475),(4,typedRow476),(5,typedRow477),(6,typedRow478),(7,typedRow479),(8,typedRow480)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S3_1_3_5_6_7_8_9_10 : detFuel 8 SixDet16M [1, 3, 5, 6, 7, 8, 9, 10] 3 = SixDet16S3_1_3_5_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 2) (detFuel 7 SixDet16M [1, 5, 6, 7, 8, 9, 10] 4))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet16M [1, 3, 5, 7, 8, 9, 10] 4))) ([])) = SixDet16S3_1_3_5_6_7_8_9_10Val
  rw [SixDet16S4_1_5_6_7_8_9_10, SixDet16S4_1_3_5_7_8_9_10]
  all_goals decide +kernel

def typedRow481 : LPoly := [(-1,(0,0,0,1,0,0))]
def typedRow482 : LPoly := [(-15,(0,0,0,1,0,0)),(1,(1,0,0,1,0,0))]
def typedRow483 : LPoly := [(-1,(-1,0,0,1,1,0)),(-85,(0,0,0,1,0,0)),(-1,(0,0,0,1,1,0)),(11,(1,0,0,1,0,0))]
def typedRow484 : LPoly := [(-9,(-1,0,0,1,1,0)),(-1,(0,-1,0,1,0,0)),(-1,(0,0,-1,1,0,0)),(-229,(0,0,0,1,0,0)),(-8,(0,0,0,1,1,0)),(-1,(0,0,1,1,0,0)),(-1,(0,1,0,1,0,0)),(1,(0,1,0,1,1,0)),(42,(1,0,0,1,0,0)),(1,(1,1,0,1,0,0))]
def typedRow485 : LPoly := [(-26,(-1,0,0,1,1,0)),(-1,(-1,1,0,1,1,0)),(-5,(0,-1,0,1,0,0)),(-7,(0,0,-1,1,0,0)),(-300,(0,0,0,1,0,0)),(-20,(0,0,0,1,1,0)),(-7,(0,0,1,1,0,0)),(-5,(0,1,0,1,0,0)),(5,(0,1,0,1,1,0)),(1,(1,0,-1,1,0,0)),(67,(1,0,0,1,0,0)),(1,(1,0,1,1,0,0)),(5,(1,1,0,1,0,0))]
def typedRow486 : LPoly := [(-1,(-1,0,-1,1,1,0)),(-27,(-1,0,0,1,1,0)),(-1,(-1,0,1,1,1,0)),(-3,(-1,1,0,1,1,0)),(-1,(0,-1,-1,1,0,0)),(-7,(0,-1,0,1,0,0)),(-14,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,1,0)),(-171,(0,0,0,1,0,0)),(-18,(0,0,0,1,1,0)),(-14,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(-7,(0,1,0,1,0,0)),(7,(0,1,0,1,1,0)),(-1,(0,1,1,1,0,0)),(1,(0,1,1,1,1,0)),(3,(1,0,-1,1,0,0)),(41,(1,0,0,1,0,0)),(3,(1,0,1,1,0,0)),(7,(1,1,0,1,0,0))]
def typedRow487 : LPoly := [(1,(1,1,1,1,0,0))]
def typedRow488 : LPoly := (typedRow486++typedRow487)
def typedRow489 : LPoly := [(-2,(-1,0,-1,1,1,0)),(-7,(-1,0,0,1,1,0)),(-2,(-1,0,1,1,1,0)),(-1,(-1,1,0,1,1,0)),(-1,(-1,1,1,1,1,0)),(-2,(0,-1,-1,1,0,0)),(-2,(0,-1,0,1,0,0)),(-7,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,1,0)),(-30,(0,0,0,1,0,0)),(-5,(0,0,0,1,1,0)),(-7,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(-2,(0,1,0,1,0,0)),(2,(0,1,0,1,1,0)),(-2,(0,1,1,1,0,0)),(2,(0,1,1,1,1,0)),(1,(1,0,-1,1,0,0)),(7,(1,0,0,1,0,0)),(1,(1,0,1,1,0,0))]
def typedRow490 : LPoly := [(2,(1,1,0,1,0,0)),(2,(1,1,1,1,0,0))]
def typedRow491 : LPoly := (typedRow489++typedRow490)
def SixDet16S3_1_4_5_6_7_8_9_10Val : UPoly := [(2,typedRow481),(3,typedRow482),(4,typedRow483),(5,typedRow484),(6,typedRow485),(7,typedRow488),(8,typedRow491)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S3_1_4_5_6_7_8_9_10 : detFuel 8 SixDet16M [1, 4, 5, 6, 7, 8, 9, 10] 3 = SixDet16S3_1_4_5_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet16M [1, 5, 6, 7, 8, 9, 10] 4))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet16M [1, 4, 5, 7, 8, 9, 10] 4))) ([])) = SixDet16S3_1_4_5_6_7_8_9_10Val
  rw [SixDet16S4_1_5_6_7_8_9_10, SixDet16S4_1_4_5_7_8_9_10]
  all_goals decide +kernel

def typedRow492 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow493 : LPoly := [(-14,(0,0,0,0,0,0)),(1,(1,0,0,0,-1,0))]
def typedRow494 : LPoly := [(-1,(-1,0,0,0,0,0)),(-1,(0,0,0,0,-1,0)),(-72,(0,0,0,0,0,0)),(10,(1,0,0,0,-1,0))]
def typedRow495 : LPoly := [(-9,(-1,0,0,0,0,0)),(1,(0,-1,0,0,-1,0)),(-1,(0,-1,0,0,0,0)),(-1,(0,0,-1,0,0,0)),(-8,(0,0,0,0,-1,0)),(-169,(0,0,0,0,0,0)),(-1,(0,0,1,0,0,0)),(-1,(0,1,0,0,0,0)),(1,(1,-1,0,0,-1,0)),(34,(1,0,0,0,-1,0))]
def typedRow496 : LPoly := [(-1,(-1,-1,0,0,0,0)),(-25,(-1,0,0,0,0,0)),(5,(0,-1,0,0,-1,0)),(-4,(0,-1,0,0,0,0)),(-6,(0,0,-1,0,0,0)),(-20,(0,0,0,0,-1,0)),(-182,(0,0,0,0,0,0)),(-6,(0,0,1,0,0,0)),(-4,(0,1,0,0,0,0)),(4,(1,-1,0,0,-1,0)),(1,(1,0,-1,0,-1,0)),(46,(1,0,0,0,-1,0)),(1,(1,0,1,0,-1,0))]
def typedRow497 : LPoly := [(-3,(-1,-1,0,0,0,0)),(-1,(-1,0,-1,0,0,0)),(-24,(-1,0,0,0,0,0)),(-1,(-1,0,1,0,0,0)),(1,(0,-1,-1,0,-1,0)),(-1,(0,-1,-1,0,0,0)),(7,(0,-1,0,0,-1,0)),(-4,(0,-1,0,0,0,0)),(-1,(0,0,-1,0,-1,0)),(-9,(0,0,-1,0,0,0)),(-18,(0,0,0,0,-1,0)),(-79,(0,0,0,0,0,0)),(-1,(0,0,1,0,-1,0)),(-9,(0,0,1,0,0,0)),(-4,(0,1,0,0,0,0)),(-1,(0,1,1,0,0,0)),(1,(1,-1,-1,0,-1,0)),(4,(1,-1,0,0,-1,0)),(3,(1,0,-1,0,-1,0)),(21,(1,0,0,0,-1,0))]
def typedRow498 : LPoly := [(3,(1,0,1,0,-1,0))]
def typedRow499 : LPoly := (typedRow497++typedRow498)
def typedRow500 : LPoly := [(-1,(-1,-1,-1,0,0,0)),(-1,(-1,-1,0,0,0,0)),(-1,(-1,0,-1,0,0,0)),(-6,(-1,0,0,0,0,0)),(-1,(-1,0,1,0,0,0)),(2,(0,-1,-1,0,-1,0)),(-1,(0,-1,-1,0,0,0)),(2,(0,-1,0,0,-1,0)),(-1,(0,-1,0,0,0,0)),(-1,(0,0,-1,0,-1,0)),(-3,(0,0,-1,0,0,0)),(-5,(0,0,0,0,-1,0)),(-10,(0,0,0,0,0,0)),(-1,(0,0,1,0,-1,0)),(-3,(0,0,1,0,0,0)),(-1,(0,1,0,0,0,0)),(-1,(0,1,1,0,0,0)),(1,(1,-1,-1,0,-1,0)),(1,(1,-1,0,0,-1,0)),(1,(1,0,-1,0,-1,0))]
def typedRow501 : LPoly := [(2,(1,0,0,0,-1,0)),(1,(1,0,1,0,-1,0))]
def typedRow502 : LPoly := (typedRow500++typedRow501)
def SixDet16S3_2_3_4_6_7_8_9_10Val : UPoly := [(2,typedRow492),(3,typedRow493),(4,typedRow494),(5,typedRow495),(6,typedRow496),(7,typedRow499),(8,typedRow502)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S3_2_3_4_6_7_8_9_10 : detFuel 8 SixDet16M [2, 3, 4, 6, 7, 8, 9, 10] 3 = SixDet16S3_2_3_4_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet16M [3, 4, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.diag 2) (detFuel 7 SixDet16M [2, 4, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet16M [2, 3, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet16M [2, 3, 4, 7, 8, 9, 10] 4))) ([])))) = SixDet16S3_2_3_4_6_7_8_9_10Val
  rw [SixDet16S4_3_4_6_7_8_9_10, SixDet16S4_2_4_6_7_8_9_10, SixDet16S4_2_3_6_7_8_9_10, SixDet16S4_2_3_4_7_8_9_10]
  all_goals decide +kernel

def typedRow503 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow504 : LPoly := [(-17,(0,0,0,0,0,0))]
def typedRow505 : LPoly := [(-1,(-1,0,0,0,0,0)),(-113,(0,0,0,0,0,0))]
def typedRow506 : LPoly := [(-12,(-1,0,0,0,0,0)),(-1,(0,-1,0,0,0,0)),(-1,(0,0,-1,0,0,0)),(-374,(0,0,0,0,0,0)),(-1,(0,0,1,0,0,0)),(-1,(0,1,0,0,0,0))]
def typedRow507 : LPoly := [(-1,(-1,-1,0,0,0,0)),(-51,(-1,0,0,0,0,0)),(-7,(0,-1,0,0,0,0)),(-9,(0,0,-1,0,0,0)),(-1,(0,0,0,0,-1,0)),(-647,(0,0,0,0,0,0)),(-9,(0,0,1,0,0,0)),(-7,(0,1,0,0,0,0))]
def typedRow508 : LPoly := [(-6,(-1,-1,0,0,0,0)),(-1,(-1,0,-1,0,0,0)),(-92,(-1,0,0,0,0,0)),(-1,(-1,0,1,0,0,0)),(-1,(0,-1,-1,0,0,0)),(1,(0,-1,0,0,-1,0)),(-16,(0,-1,0,0,0,0)),(-26,(0,0,-1,0,0,0)),(-7,(0,0,0,0,-1,0)),(-559,(0,0,0,0,0,0)),(-26,(0,0,1,0,0,0)),(-16,(0,1,0,0,0,0)),(-1,(0,1,1,0,0,0))]
def typedRow509 : LPoly := [(-1,(-1,-1,-1,0,0,0)),(-10,(-1,-1,0,0,0,0)),(-4,(-1,0,-1,0,0,0)),(-65,(-1,0,0,0,0,0)),(-4,(-1,0,1,0,0,0)),(-4,(0,-1,-1,0,0,0)),(3,(0,-1,0,0,-1,0)),(-13,(0,-1,0,0,0,0)),(-26,(0,0,-1,0,0,0)),(-13,(0,0,0,0,-1,0)),(-208,(0,0,0,0,0,0)),(-26,(0,0,1,0,0,0)),(-13,(0,1,0,0,0,0)),(-4,(0,1,1,0,0,0))]
def typedRow510 : LPoly := [(-3,(-1,-1,-1,0,0,0)),(-3,(-1,-1,0,0,0,0)),(-2,(-1,0,-1,0,0,0)),(-13,(-1,0,0,0,0,0)),(-2,(-1,0,1,0,0,0)),(1,(0,-1,-1,0,-1,0)),(-3,(0,-1,-1,0,0,0)),(1,(0,-1,0,0,-1,0)),(-3,(0,-1,0,0,0,0)),(-1,(0,0,-1,0,-1,0)),(-7,(0,0,-1,0,0,0)),(-5,(0,0,0,0,-1,0)),(-23,(0,0,0,0,0,0)),(-1,(0,0,1,0,-1,0)),(-7,(0,0,1,0,0,0)),(-3,(0,1,0,0,0,0)),(-3,(0,1,1,0,0,0))]
def SixDet16S3_2_3_5_6_7_8_9_10Val : UPoly := [(1,typedRow503),(2,typedRow504),(3,typedRow505),(4,typedRow506),(5,typedRow507),(6,typedRow508),(7,typedRow509),(8,typedRow510)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S3_2_3_5_6_7_8_9_10 : detFuel 8 SixDet16M [2, 3, 5, 6, 7, 8, 9, 10] 3 = SixDet16S3_2_3_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet16M [3, 5, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.diag 2) (detFuel 7 SixDet16M [2, 5, 6, 7, 8, 9, 10] 4))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet16M [2, 3, 5, 7, 8, 9, 10] 4))) ([]))) = SixDet16S3_2_3_5_6_7_8_9_10Val
  rw [SixDet16S4_3_5_6_7_8_9_10, SixDet16S4_2_5_6_7_8_9_10, SixDet16S4_2_3_5_7_8_9_10]
  all_goals decide +kernel

def typedRow511 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow512 : LPoly := [(18,(0,0,0,0,0,0))]
def typedRow513 : LPoly := [(127,(0,0,0,0,0,0)),(1,(1,0,0,0,0,0))]
def typedRow514 : LPoly := [(1,(-1,0,0,0,1,0)),(1,(0,-1,0,0,0,0)),(1,(0,0,-1,0,0,0)),(448,(0,0,0,0,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,0)),(1,(1,0,0,0,-1,0)),(12,(1,0,0,0,0,0))]
def typedRow515 : LPoly := [(9,(-1,0,0,0,1,0)),(7,(0,-1,0,0,0,0)),(10,(0,0,-1,0,0,0)),(833,(0,0,0,0,0,0)),(1,(0,0,0,0,1,0)),(10,(0,0,1,0,0,0)),(7,(0,1,0,0,0,0)),(9,(1,0,0,0,-1,0)),(51,(1,0,0,0,0,0)),(1,(1,1,0,0,0,0))]
def typedRow516 : LPoly := [(26,(-1,0,0,0,1,0)),(1,(-1,1,0,0,1,0)),(1,(0,-1,-1,0,0,0)),(15,(0,-1,0,0,0,0)),(32,(0,0,-1,0,0,0)),(788,(0,0,0,0,0,0)),(7,(0,0,0,0,1,0)),(32,(0,0,1,0,0,0)),(15,(0,1,0,0,0,0)),(-1,(0,1,0,0,1,0)),(1,(0,1,1,0,0,0)),(1,(1,-1,0,0,-1,0)),(1,(1,0,-1,0,0,0)),(26,(1,0,0,0,-1,0)),(92,(1,0,0,0,0,0)),(1,(1,0,1,0,0,0)),(6,(1,1,0,0,0,0))]
def typedRow517 : LPoly := [(1,(-1,0,-1,0,1,0)),(27,(-1,0,0,0,1,0)),(1,(-1,0,1,0,1,0)),(3,(-1,1,0,0,1,0)),(4,(0,-1,-1,0,0,0)),(10,(0,-1,0,0,0,0)),(36,(0,0,-1,0,0,0)),(335,(0,0,0,0,0,0)),(13,(0,0,0,0,1,0)),(36,(0,0,1,0,0,0)),(10,(0,1,0,0,0,0)),(-3,(0,1,0,0,1,0)),(4,(0,1,1,0,0,0)),(3,(1,-1,0,0,-1,0)),(1,(1,0,-1,0,-1,0)),(4,(1,0,-1,0,0,0)),(27,(1,0,0,0,-1,0)),(65,(1,0,0,0,0,0)),(1,(1,0,1,0,-1,0)),(4,(1,0,1,0,0,0))]
def typedRow518 : LPoly := [(10,(1,1,0,0,0,0)),(1,(1,1,1,0,0,0))]
def typedRow519 : LPoly := (typedRow517++typedRow518)
def typedRow520 : LPoly := [(2,(-1,0,-1,0,1,0)),(7,(-1,0,0,0,1,0)),(2,(-1,0,1,0,1,0)),(1,(-1,1,0,0,1,0)),(1,(-1,1,1,0,1,0)),(2,(0,-1,-1,0,0,0)),(2,(0,-1,0,0,0,0)),(11,(0,0,-1,0,0,0)),(1,(0,0,-1,0,1,0)),(47,(0,0,0,0,0,0)),(5,(0,0,0,0,1,0)),(11,(0,0,1,0,0,0)),(1,(0,0,1,0,1,0)),(2,(0,1,0,0,0,0)),(-1,(0,1,0,0,1,0)),(2,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0)),(1,(1,-1,-1,0,-1,0)),(1,(1,-1,0,0,-1,0)),(2,(1,0,-1,0,-1,0))]
def typedRow521 : LPoly := [(2,(1,0,-1,0,0,0)),(7,(1,0,0,0,-1,0)),(13,(1,0,0,0,0,0)),(2,(1,0,1,0,-1,0)),(2,(1,0,1,0,0,0)),(3,(1,1,0,0,0,0)),(3,(1,1,1,0,0,0))]
def typedRow522 : LPoly := (typedRow520++typedRow521)
def SixDet16S3_2_4_5_6_7_8_9_10Val : UPoly := [(1,typedRow511),(2,typedRow512),(3,typedRow513),(4,typedRow514),(5,typedRow515),(6,typedRow516),(7,typedRow519),(8,typedRow522)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S3_2_4_5_6_7_8_9_10 : detFuel 8 SixDet16M [2, 4, 5, 6, 7, 8, 9, 10] 3 = SixDet16S3_2_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet16M [4, 5, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet16M [2, 5, 6, 7, 8, 9, 10] 4))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet16M [2, 4, 5, 7, 8, 9, 10] 4))) ([]))) = SixDet16S3_2_4_5_6_7_8_9_10Val
  rw [SixDet16S4_4_5_6_7_8_9_10, SixDet16S4_2_5_6_7_8_9_10, SixDet16S4_2_4_5_7_8_9_10]
  all_goals decide +kernel

def typedRow523 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow524 : LPoly := [(21,(0,0,0,0,0,0))]
def typedRow525 : LPoly := [(179,(0,0,0,0,0,0))]
def typedRow526 : LPoly := [(1,(-1,0,0,0,0,0)),(1,(-1,0,0,0,1,0)),(1,(0,-1,0,0,0,0)),(1,(0,0,-1,0,0,0)),(800,(0,0,0,0,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,0)),(1,(1,0,0,0,-1,0)),(1,(1,0,0,0,0,0))]
def typedRow527 : LPoly := [(12,(-1,0,0,0,0,0)),(11,(-1,0,0,0,1,0)),(10,(0,-1,0,0,0,0)),(13,(0,0,-1,0,0,0)),(2018,(0,0,0,0,0,0)),(13,(0,0,1,0,0,0)),(10,(0,1,0,0,0,0)),(11,(1,0,0,0,-1,0)),(12,(1,0,0,0,0,0))]
def typedRow528 : LPoly := [(1,(-1,-1,0,0,0,0)),(51,(-1,0,0,0,0,0)),(43,(-1,0,0,0,1,0)),(1,(-1,1,0,0,1,0)),(1,(0,-1,-1,0,0,0)),(36,(0,-1,0,0,0,0)),(60,(0,0,-1,0,0,0)),(1,(0,0,0,0,-1,0)),(2873,(0,0,0,0,0,0)),(1,(0,0,0,0,1,0)),(60,(0,0,1,0,0,0)),(36,(0,1,0,0,0,0)),(1,(0,1,1,0,0,0)),(1,(1,-1,0,0,-1,0)),(43,(1,0,0,0,-1,0)),(51,(1,0,0,0,0,0)),(1,(1,1,0,0,0,0))]
def typedRow529 : LPoly := [(6,(-1,-1,0,0,0,0)),(1,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,1,0)),(92,(-1,0,0,0,0,0)),(72,(-1,0,0,0,1,0)),(1,(-1,0,1,0,0,0)),(1,(-1,0,1,0,1,0)),(5,(-1,1,0,0,1,0)),(7,(0,-1,-1,0,0,0)),(-1,(0,-1,0,0,-1,0)),(56,(0,-1,0,0,0,0)),(119,(0,0,-1,0,0,0)),(7,(0,0,0,0,-1,0)),(2175,(0,0,0,0,0,0)),(7,(0,0,0,0,1,0)),(119,(0,0,1,0,0,0)),(56,(0,1,0,0,0,0)),(-1,(0,1,0,0,1,0)),(7,(0,1,1,0,0,0)),(5,(1,-1,0,0,-1,0))]
def typedRow530 : LPoly := [(1,(1,0,-1,0,-1,0)),(1,(1,0,-1,0,0,0)),(72,(1,0,0,0,-1,0)),(92,(1,0,0,0,0,0)),(1,(1,0,1,0,-1,0)),(1,(1,0,1,0,0,0)),(6,(1,1,0,0,0,0))]
def typedRow531 : LPoly := (typedRow529++typedRow530)
def typedRow532 : LPoly := [(1,(-1,-1,-1,0,0,0)),(10,(-1,-1,0,0,0,0)),(4,(-1,0,-1,0,0,0)),(4,(-1,0,-1,0,1,0)),(65,(-1,0,0,0,0,0)),(48,(-1,0,0,0,1,0)),(4,(-1,0,1,0,0,0)),(4,(-1,0,1,0,1,0)),(7,(-1,1,0,0,1,0)),(1,(-1,1,1,0,1,0)),(14,(0,-1,-1,0,0,0)),(-3,(0,-1,0,0,-1,0)),(35,(0,-1,0,0,0,0)),(96,(0,0,-1,0,0,0)),(13,(0,0,0,0,-1,0)),(760,(0,0,0,0,0,0)),(13,(0,0,0,0,1,0)),(96,(0,0,1,0,0,0)),(35,(0,1,0,0,0,0)),(-3,(0,1,0,0,1,0))]
def typedRow533 : LPoly := [(14,(0,1,1,0,0,0)),(1,(1,-1,-1,0,-1,0)),(7,(1,-1,0,0,-1,0)),(4,(1,0,-1,0,-1,0)),(4,(1,0,-1,0,0,0)),(48,(1,0,0,0,-1,0)),(65,(1,0,0,0,0,0)),(4,(1,0,1,0,-1,0)),(4,(1,0,1,0,0,0)),(10,(1,1,0,0,0,0)),(1,(1,1,1,0,0,0))]
def typedRow534 : LPoly := (typedRow532++typedRow533)
def typedRow535 : LPoly := [(3,(-1,-1,-1,0,0,0)),(3,(-1,-1,0,0,0,0)),(2,(-1,0,-1,0,0,0)),(3,(-1,0,-1,0,1,0)),(13,(-1,0,0,0,0,0)),(9,(-1,0,0,0,1,0)),(2,(-1,0,1,0,0,0)),(3,(-1,0,1,0,1,0)),(2,(-1,1,0,0,1,0)),(2,(-1,1,1,0,1,0)),(-1,(0,-1,-1,0,-1,0)),(7,(0,-1,-1,0,0,0)),(-1,(0,-1,0,0,-1,0)),(7,(0,-1,0,0,0,0)),(1,(0,0,-1,0,-1,0)),(24,(0,0,-1,0,0,0)),(1,(0,0,-1,0,1,0)),(5,(0,0,0,0,-1,0)),(87,(0,0,0,0,0,0)),(5,(0,0,0,0,1,0))]
def typedRow536 : LPoly := [(1,(0,0,1,0,-1,0)),(24,(0,0,1,0,0,0)),(1,(0,0,1,0,1,0)),(7,(0,1,0,0,0,0)),(-1,(0,1,0,0,1,0)),(7,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0)),(2,(1,-1,-1,0,-1,0)),(2,(1,-1,0,0,-1,0)),(3,(1,0,-1,0,-1,0)),(2,(1,0,-1,0,0,0)),(9,(1,0,0,0,-1,0)),(13,(1,0,0,0,0,0)),(3,(1,0,1,0,-1,0)),(2,(1,0,1,0,0,0)),(3,(1,1,0,0,0,0)),(3,(1,1,1,0,0,0))]
def typedRow537 : LPoly := (typedRow535++typedRow536)
def SixDet16S3_3_4_5_6_7_8_9_10Val : UPoly := [(0,typedRow523),(1,typedRow524),(2,typedRow525),(3,typedRow526),(4,typedRow527),(5,typedRow528),(6,typedRow531),(7,typedRow534),(8,typedRow537)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S3_3_4_5_6_7_8_9_10 : detFuel 8 SixDet16M [3, 4, 5, 6, 7, 8, 9, 10] 3 = SixDet16S3_3_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.diag 2) (detFuel 7 SixDet16M [4, 5, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet16M [3, 5, 6, 7, 8, 9, 10] 4))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet16M [3, 4, 5, 7, 8, 9, 10] 4))) ([]))) = SixDet16S3_3_4_5_6_7_8_9_10Val
  rw [SixDet16S4_4_5_6_7_8_9_10, SixDet16S4_3_5_6_7_8_9_10, SixDet16S4_3_4_5_7_8_9_10]
  all_goals decide +kernel

def typedRow538 : LPoly := [(-1,(0,0,0,1,0,1))]
def typedRow539 : LPoly := [(1,(0,0,0,0,0,1)),(-17,(0,0,0,1,0,1))]
def typedRow540 : LPoly := [(14,(0,0,0,0,0,1)),(-114,(0,0,0,1,0,1))]
def typedRow541 : LPoly := [(1,(-1,0,0,0,0,1)),(-1,(0,-1,0,1,0,1)),(-1,(0,0,-1,1,0,1)),(72,(0,0,0,0,0,1)),(-386,(0,0,0,1,0,1)),(-1,(0,0,1,1,0,1)),(-1,(0,1,0,1,0,1))]
def typedRow542 : LPoly := [(9,(-1,0,0,0,0,1)),(1,(0,-1,0,0,0,1)),(-7,(0,-1,0,1,0,1)),(1,(0,0,-1,0,0,1)),(-9,(0,0,-1,1,0,1)),(169,(0,0,0,0,0,1)),(-699,(0,0,0,1,0,1)),(1,(0,0,1,0,0,1)),(-9,(0,0,1,1,0,1)),(1,(0,1,0,0,0,1)),(-7,(0,1,0,1,0,1))]
def typedRow543 : LPoly := [(1,(-1,-1,0,0,0,1)),(25,(-1,0,0,0,0,1)),(-1,(0,-1,-1,1,0,1)),(4,(0,-1,0,0,0,1)),(-16,(0,-1,0,1,0,1)),(6,(0,0,-1,0,0,1)),(-27,(0,0,-1,1,0,1)),(182,(0,0,0,0,0,1)),(-657,(0,0,0,1,0,1)),(6,(0,0,1,0,0,1)),(-27,(0,0,1,1,0,1)),(4,(0,1,0,0,0,1)),(-16,(0,1,0,1,0,1)),(-1,(0,1,1,1,0,1))]
def typedRow544 : LPoly := [(3,(-1,-1,0,0,0,1)),(1,(-1,0,-1,0,0,1)),(24,(-1,0,0,0,0,1)),(1,(-1,0,1,0,0,1)),(1,(0,-1,-1,0,0,1)),(-4,(0,-1,-1,1,0,1)),(4,(0,-1,0,0,0,1)),(-13,(0,-1,0,1,0,1)),(9,(0,0,-1,0,0,1)),(-31,(0,0,-1,1,0,1)),(79,(0,0,0,0,0,1)),(-284,(0,0,0,1,0,1)),(9,(0,0,1,0,0,1)),(-31,(0,0,1,1,0,1)),(4,(0,1,0,0,0,1)),(-13,(0,1,0,1,0,1)),(1,(0,1,1,0,0,1)),(-4,(0,1,1,1,0,1))]
def typedRow545 : LPoly := [(1,(-1,-1,-1,0,0,1)),(1,(-1,-1,0,0,0,1)),(1,(-1,0,-1,0,0,1)),(6,(-1,0,0,0,0,1)),(1,(-1,0,1,0,0,1)),(1,(0,-1,-1,0,0,1)),(-3,(0,-1,-1,1,0,1)),(1,(0,-1,0,0,0,1)),(-3,(0,-1,0,1,0,1)),(3,(0,0,-1,0,0,1)),(-11,(0,0,-1,1,0,1)),(10,(0,0,0,0,0,1)),(-41,(0,0,0,1,0,1)),(3,(0,0,1,0,0,1)),(-11,(0,0,1,1,0,1)),(1,(0,1,0,0,0,1)),(-3,(0,1,0,1,0,1)),(1,(0,1,1,0,0,1)),(-3,(0,1,1,1,0,1))]
def SixDet16S2_0_1_2_3_6_7_8_9_10Val : UPoly := [(2,typedRow538),(3,typedRow539),(4,typedRow540),(5,typedRow541),(6,typedRow542),(7,typedRow543),(8,typedRow544),(9,typedRow545)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S2_0_1_2_3_6_7_8_9_10 : detFuel 9 SixDet16M [0, 1, 2, 3, 6, 7, 8, 9, 10] 2 = SixDet16S2_0_1_2_3_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet16M [0, 2, 3, 6, 7, 8, 9, 10] 3))) (addUP (mulEntry (Entry.diag 2) (detFuel 8 SixDet16M [0, 1, 3, 6, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet16M [0, 1, 2, 6, 7, 8, 9, 10] 3))) ([]))) = SixDet16S2_0_1_2_3_6_7_8_9_10Val
  rw [SixDet16S3_0_2_3_6_7_8_9_10, SixDet16S3_0_1_3_6_7_8_9_10, SixDet16S3_0_1_2_6_7_8_9_10]
  all_goals decide +kernel

def typedRow546 : LPoly := [(-1,(0,0,0,0,0,1))]
def typedRow547 : LPoly := [(-18,(0,0,0,0,0,1)),(1,(0,0,0,1,0,1))]
def typedRow548 : LPoly := [(-127,(0,0,0,0,0,1)),(14,(0,0,0,1,0,1))]
def typedRow549 : LPoly := [(-1,(-1,0,0,0,0,1)),(-1,(0,-1,0,0,0,1)),(-1,(0,0,-1,0,0,1)),(-449,(0,0,0,0,0,1)),(72,(0,0,0,1,0,1)),(-1,(0,0,1,0,0,1)),(-1,(0,1,0,0,0,1)),(-1,(1,0,0,0,0,1)),(1,(1,0,0,1,0,1))]
def typedRow550 : LPoly := [(-9,(-1,0,0,0,0,1)),(-7,(0,-1,0,0,0,1)),(1,(0,-1,0,1,0,1)),(-10,(0,0,-1,0,0,1)),(1,(0,0,-1,1,0,1)),(-842,(0,0,0,0,0,1)),(169,(0,0,0,1,0,1)),(-10,(0,0,1,0,0,1)),(1,(0,0,1,1,0,1)),(-7,(0,1,0,0,0,1)),(1,(0,1,0,1,0,1)),(-9,(1,0,0,0,0,1)),(9,(1,0,0,1,0,1))]
def typedRow551 : LPoly := [(-1,(-1,-1,0,0,0,1)),(-25,(-1,0,0,0,0,1)),(-1,(0,-1,-1,0,0,1)),(-16,(0,-1,0,0,0,1)),(4,(0,-1,0,1,0,1)),(-32,(0,0,-1,0,0,1)),(6,(0,0,-1,1,0,1)),(-812,(0,0,0,0,0,1)),(182,(0,0,0,1,0,1)),(-32,(0,0,1,0,0,1)),(6,(0,0,1,1,0,1)),(-16,(0,1,0,0,0,1)),(4,(0,1,0,1,0,1)),(-1,(0,1,1,0,0,1)),(-25,(1,0,0,0,0,1)),(25,(1,0,0,1,0,1)),(-1,(1,1,0,0,0,1)),(1,(1,1,0,1,0,1))]
def typedRow552 : LPoly := [(-3,(-1,-1,0,0,0,1)),(-1,(-1,0,-1,0,0,1)),(-24,(-1,0,0,0,0,1)),(-1,(-1,0,1,0,0,1)),(-4,(0,-1,-1,0,0,1)),(1,(0,-1,-1,1,0,1)),(-13,(0,-1,0,0,0,1)),(4,(0,-1,0,1,0,1)),(-38,(0,0,-1,0,0,1)),(9,(0,0,-1,1,0,1)),(-356,(0,0,0,0,0,1)),(79,(0,0,0,1,0,1)),(-38,(0,0,1,0,0,1)),(9,(0,0,1,1,0,1)),(-13,(0,1,0,0,0,1)),(4,(0,1,0,1,0,1)),(-4,(0,1,1,0,0,1)),(1,(0,1,1,1,0,1)),(-1,(1,0,-1,0,0,1)),(1,(1,0,-1,1,0,1))]
def typedRow553 : LPoly := [(-24,(1,0,0,0,0,1)),(24,(1,0,0,1,0,1)),(-1,(1,0,1,0,0,1)),(1,(1,0,1,1,0,1)),(-3,(1,1,0,0,0,1)),(3,(1,1,0,1,0,1))]
def typedRow554 : LPoly := (typedRow552++typedRow553)
def typedRow555 : LPoly := [(-1,(-1,-1,-1,0,0,1)),(-1,(-1,-1,0,0,0,1)),(-1,(-1,0,-1,0,0,1)),(-6,(-1,0,0,0,0,1)),(-1,(-1,0,1,0,0,1)),(-3,(0,-1,-1,0,0,1)),(1,(0,-1,-1,1,0,1)),(-3,(0,-1,0,0,0,1)),(1,(0,-1,0,1,0,1)),(-14,(0,0,-1,0,0,1)),(3,(0,0,-1,1,0,1)),(-51,(0,0,0,0,0,1)),(10,(0,0,0,1,0,1)),(-14,(0,0,1,0,0,1)),(3,(0,0,1,1,0,1)),(-3,(0,1,0,0,0,1)),(1,(0,1,0,1,0,1)),(-3,(0,1,1,0,0,1)),(1,(0,1,1,1,0,1)),(-1,(1,0,-1,0,0,1))]
def typedRow556 : LPoly := [(1,(1,0,-1,1,0,1)),(-6,(1,0,0,0,0,1)),(6,(1,0,0,1,0,1)),(-1,(1,0,1,0,0,1)),(1,(1,0,1,1,0,1)),(-1,(1,1,0,0,0,1)),(1,(1,1,0,1,0,1)),(-1,(1,1,1,0,0,1)),(1,(1,1,1,1,0,1))]
def typedRow557 : LPoly := (typedRow555++typedRow556)
def SixDet16S2_0_1_3_4_6_7_8_9_10Val : UPoly := [(2,typedRow546),(3,typedRow547),(4,typedRow548),(5,typedRow549),(6,typedRow550),(7,typedRow551),(8,typedRow554),(9,typedRow557)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S2_0_1_3_4_6_7_8_9_10 : detFuel 9 SixDet16M [0, 1, 3, 4, 6, 7, 8, 9, 10] 2 = SixDet16S2_0_1_3_4_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet16M [0, 3, 4, 6, 7, 8, 9, 10] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet16M [0, 1, 4, 6, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet16M [0, 1, 3, 6, 7, 8, 9, 10] 3))) ([]))) = SixDet16S2_0_1_3_4_6_7_8_9_10Val
  rw [SixDet16S3_0_3_4_6_7_8_9_10, SixDet16S3_0_1_4_6_7_8_9_10, SixDet16S3_0_1_3_6_7_8_9_10]
  all_goals decide +kernel

def typedRow558 : LPoly := [(-1,(0,0,0,0,0,1))]
def typedRow559 : LPoly := [(-20,(0,0,0,0,0,1))]
def typedRow560 : LPoly := [(-161,(0,0,0,0,0,1))]
def typedRow561 : LPoly := [(-1,(-1,0,0,0,0,1)),(-1,(0,-1,0,0,0,1)),(-1,(0,0,-1,0,0,1)),(-674,(0,0,0,0,0,1)),(-1,(0,0,1,0,0,1)),(-1,(0,1,0,0,0,1)),(-1,(1,0,0,0,0,1))]
def typedRow562 : LPoly := [(-10,(-1,0,0,0,0,1)),(-9,(0,-1,0,0,0,1)),(-12,(0,0,-1,0,0,1)),(-1584,(0,0,0,0,0,1)),(-12,(0,0,1,0,0,1)),(-9,(0,1,0,0,0,1)),(-10,(1,0,0,0,0,1))]
def typedRow563 : LPoly := [(-1,(-1,-1,0,0,0,1)),(-34,(-1,0,0,0,0,1)),(-1,(0,-1,-1,0,0,1)),(-28,(0,-1,0,0,0,1)),(-50,(0,0,-1,0,0,1)),(-2106,(0,0,0,0,0,1)),(-50,(0,0,1,0,0,1)),(-28,(0,1,0,0,0,1)),(-1,(0,1,1,0,0,1)),(-34,(1,0,0,0,0,1)),(-1,(1,1,0,0,0,1))]
def typedRow564 : LPoly := [(-4,(-1,-1,0,0,0,1)),(-1,(-1,0,-1,0,0,1)),(-49,(-1,0,0,0,0,1)),(-1,(-1,0,1,0,0,1)),(-6,(0,-1,-1,0,0,1)),(-37,(0,-1,0,0,0,1)),(-89,(0,0,-1,0,0,1)),(-1516,(0,0,0,0,0,1)),(-89,(0,0,1,0,0,1)),(-37,(0,1,0,0,0,1)),(-6,(0,1,1,0,0,1)),(-1,(1,0,-1,0,0,1)),(-49,(1,0,0,0,0,1)),(-1,(1,0,1,0,0,1)),(-4,(1,1,0,0,0,1))]
def typedRow565 : LPoly := [(-1,(-1,-1,-1,0,0,1)),(-4,(-1,-1,0,0,0,1)),(-2,(-1,0,-1,0,0,1)),(-30,(-1,0,0,0,0,1)),(-2,(-1,0,1,0,0,1)),(-9,(0,-1,-1,0,0,1)),(-21,(0,-1,0,0,0,1)),(-68,(0,0,-1,0,0,1)),(-524,(0,0,0,0,0,1)),(-68,(0,0,1,0,0,1)),(-21,(0,1,0,0,0,1)),(-9,(0,1,1,0,0,1)),(-2,(1,0,-1,0,0,1)),(-30,(1,0,0,0,0,1)),(-2,(1,0,1,0,0,1)),(-4,(1,1,0,0,0,1)),(-1,(1,1,1,0,0,1))]
def typedRow566 : LPoly := [(-1,(-1,-1,-1,0,0,1)),(-1,(-1,-1,0,0,0,1)),(-1,(-1,0,-1,0,0,1)),(-6,(-1,0,0,0,0,1)),(-1,(-1,0,1,0,0,1)),(-4,(0,-1,-1,0,0,1)),(-4,(0,-1,0,0,0,1)),(-18,(0,0,-1,0,0,1)),(-63,(0,0,0,0,0,1)),(-18,(0,0,1,0,0,1)),(-4,(0,1,0,0,0,1)),(-4,(0,1,1,0,0,1)),(-1,(1,0,-1,0,0,1)),(-6,(1,0,0,0,0,1)),(-1,(1,0,1,0,0,1)),(-1,(1,1,0,0,0,1)),(-1,(1,1,1,0,0,1))]
def SixDet16S2_0_2_3_4_6_7_8_9_10Val : UPoly := [(1,typedRow558),(2,typedRow559),(3,typedRow560),(4,typedRow561),(5,typedRow562),(6,typedRow563),(7,typedRow564),(8,typedRow565),(9,typedRow566)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S2_0_2_3_4_6_7_8_9_10 : detFuel 9 SixDet16M [0, 2, 3, 4, 6, 7, 8, 9, 10] 2 = SixDet16S2_0_2_3_4_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 2) (detFuel 8 SixDet16M [0, 3, 4, 6, 7, 8, 9, 10] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet16M [0, 2, 4, 6, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet16M [0, 2, 3, 6, 7, 8, 9, 10] 3))) ([]))) = SixDet16S2_0_2_3_4_6_7_8_9_10Val
  rw [SixDet16S3_0_3_4_6_7_8_9_10, SixDet16S3_0_2_4_6_7_8_9_10, SixDet16S3_0_2_3_6_7_8_9_10]
  all_goals decide +kernel

def typedRow567 : LPoly := [(-1,(0,0,0,0,0,1))]
def typedRow568 : LPoly := [(1,(-1,0,0,0,1,1)),(-17,(0,0,0,0,0,1))]
def typedRow569 : LPoly := [(13,(-1,0,0,0,1,1)),(-114,(0,0,0,0,0,1))]
def typedRow570 : LPoly := [(64,(-1,0,0,0,1,1)),(1,(-1,1,0,0,1,1)),(-1,(0,-1,0,0,0,1)),(-1,(0,0,-1,0,0,1)),(-386,(0,0,0,0,0,1)),(1,(0,0,0,0,1,1)),(-1,(0,0,1,0,0,1)),(-1,(0,1,0,0,0,1))]
def typedRow571 : LPoly := [(1,(-1,0,-1,0,1,1)),(149,(-1,0,0,0,1,1)),(1,(-1,0,1,0,1,1)),(7,(-1,1,0,0,1,1)),(-7,(0,-1,0,0,0,1)),(-9,(0,0,-1,0,0,1)),(-699,(0,0,0,0,0,1)),(8,(0,0,0,0,1,1)),(-9,(0,0,1,0,0,1)),(-7,(0,1,0,0,0,1)),(-1,(0,1,0,0,1,1))]
def typedRow572 : LPoly := [(6,(-1,0,-1,0,1,1)),(166,(-1,0,0,0,1,1)),(6,(-1,0,1,0,1,1)),(16,(-1,1,0,0,1,1)),(1,(-1,1,1,0,1,1)),(-1,(0,-1,-1,0,0,1)),(-16,(0,-1,0,0,0,1)),(-27,(0,0,-1,0,0,1)),(-657,(0,0,0,0,0,1)),(20,(0,0,0,0,1,1)),(-27,(0,0,1,0,0,1)),(-16,(0,1,0,0,0,1)),(-4,(0,1,0,0,1,1)),(-1,(0,1,1,0,0,1))]
def typedRow573 : LPoly := [(10,(-1,0,-1,0,1,1)),(78,(-1,0,0,0,1,1)),(10,(-1,0,1,0,1,1)),(13,(-1,1,0,0,1,1)),(4,(-1,1,1,0,1,1)),(-4,(0,-1,-1,0,0,1)),(-13,(0,-1,0,0,0,1)),(-31,(0,0,-1,0,0,1)),(1,(0,0,-1,0,1,1)),(-284,(0,0,0,0,0,1)),(18,(0,0,0,0,1,1)),(-31,(0,0,1,0,0,1)),(1,(0,0,1,0,1,1)),(-13,(0,1,0,0,0,1)),(-4,(0,1,0,0,1,1)),(-4,(0,1,1,0,0,1)),(-1,(0,1,1,0,1,1))]
def typedRow574 : LPoly := [(4,(-1,0,-1,0,1,1)),(11,(-1,0,0,0,1,1)),(4,(-1,0,1,0,1,1)),(3,(-1,1,0,0,1,1)),(3,(-1,1,1,0,1,1)),(-3,(0,-1,-1,0,0,1)),(-3,(0,-1,0,0,0,1)),(-11,(0,0,-1,0,0,1)),(1,(0,0,-1,0,1,1)),(-41,(0,0,0,0,0,1)),(5,(0,0,0,0,1,1)),(-11,(0,0,1,0,0,1)),(1,(0,0,1,0,1,1)),(-3,(0,1,0,0,0,1)),(-1,(0,1,0,0,1,1)),(-3,(0,1,1,0,0,1)),(-1,(0,1,1,0,1,1))]
def SixDet16S2_0_2_3_5_6_7_8_9_10Val : UPoly := [(2,typedRow567),(3,typedRow568),(4,typedRow569),(5,typedRow570),(6,typedRow571),(7,typedRow572),(8,typedRow573),(9,typedRow574)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S2_0_2_3_5_6_7_8_9_10 : detFuel 9 SixDet16M [0, 2, 3, 5, 6, 7, 8, 9, 10] 2 = SixDet16S2_0_2_3_5_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 2) (detFuel 8 SixDet16M [0, 3, 5, 6, 7, 8, 9, 10] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet16M [0, 2, 5, 6, 7, 8, 9, 10] 3)) ([])) = SixDet16S2_0_2_3_5_6_7_8_9_10Val
  rw [SixDet16S3_0_3_5_6_7_8_9_10, SixDet16S3_0_2_5_6_7_8_9_10]
  all_goals decide +kernel

def typedRow575 : LPoly := [(1,(0,0,0,0,0,1))]
def typedRow576 : LPoly := [(-1,(-1,0,0,0,1,1)),(14,(0,0,0,0,0,1))]
def typedRow577 : LPoly := [(-10,(-1,0,0,0,1,1)),(72,(0,0,0,0,0,1)),(1,(0,0,0,0,1,1)),(1,(1,0,0,0,0,1))]
def typedRow578 : LPoly := [(-34,(-1,0,0,0,1,1)),(-1,(-1,1,0,0,1,1)),(1,(0,-1,0,0,0,1)),(1,(0,0,-1,0,0,1)),(169,(0,0,0,0,0,1)),(8,(0,0,0,0,1,1)),(1,(0,0,1,0,0,1)),(1,(0,1,0,0,0,1)),(-1,(0,1,0,0,1,1)),(9,(1,0,0,0,0,1))]
def typedRow579 : LPoly := [(-1,(-1,0,-1,0,1,1)),(-46,(-1,0,0,0,1,1)),(-1,(-1,0,1,0,1,1)),(-4,(-1,1,0,0,1,1)),(4,(0,-1,0,0,0,1)),(6,(0,0,-1,0,0,1)),(182,(0,0,0,0,0,1)),(20,(0,0,0,0,1,1)),(6,(0,0,1,0,0,1)),(4,(0,1,0,0,0,1)),(-5,(0,1,0,0,1,1)),(25,(1,0,0,0,0,1)),(1,(1,1,0,0,0,1))]
def typedRow580 : LPoly := [(-3,(-1,0,-1,0,1,1)),(-21,(-1,0,0,0,1,1)),(-3,(-1,0,1,0,1,1)),(-4,(-1,1,0,0,1,1)),(-1,(-1,1,1,0,1,1)),(1,(0,-1,-1,0,0,1)),(4,(0,-1,0,0,0,1)),(9,(0,0,-1,0,0,1)),(1,(0,0,-1,0,1,1)),(79,(0,0,0,0,0,1)),(18,(0,0,0,0,1,1)),(9,(0,0,1,0,0,1)),(1,(0,0,1,0,1,1)),(4,(0,1,0,0,0,1)),(-7,(0,1,0,0,1,1)),(1,(0,1,1,0,0,1)),(-1,(0,1,1,0,1,1)),(1,(1,0,-1,0,0,1)),(24,(1,0,0,0,0,1)),(1,(1,0,1,0,0,1))]
def typedRow581 : LPoly := [(3,(1,1,0,0,0,1))]
def typedRow582 : LPoly := (typedRow580++typedRow581)
def typedRow583 : LPoly := [(-1,(-1,0,-1,0,1,1)),(-2,(-1,0,0,0,1,1)),(-1,(-1,0,1,0,1,1)),(-1,(-1,1,0,0,1,1)),(-1,(-1,1,1,0,1,1)),(1,(0,-1,-1,0,0,1)),(1,(0,-1,0,0,0,1)),(3,(0,0,-1,0,0,1)),(1,(0,0,-1,0,1,1)),(10,(0,0,0,0,0,1)),(5,(0,0,0,0,1,1)),(3,(0,0,1,0,0,1)),(1,(0,0,1,0,1,1)),(1,(0,1,0,0,0,1)),(-2,(0,1,0,0,1,1)),(1,(0,1,1,0,0,1)),(-2,(0,1,1,0,1,1)),(1,(1,0,-1,0,0,1)),(6,(1,0,0,0,0,1)),(1,(1,0,1,0,0,1))]
def typedRow584 : LPoly := [(1,(1,1,0,0,0,1)),(1,(1,1,1,0,0,1))]
def typedRow585 : LPoly := (typedRow583++typedRow584)
def SixDet16S2_0_3_4_5_6_7_8_9_10Val : UPoly := [(3,typedRow575),(4,typedRow576),(5,typedRow577),(6,typedRow578),(7,typedRow579),(8,typedRow582),(9,typedRow585)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S2_0_3_4_5_6_7_8_9_10 : detFuel 9 SixDet16M [0, 3, 4, 5, 6, 7, 8, 9, 10] 2 = SixDet16S2_0_3_4_5_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet16M [0, 4, 5, 6, 7, 8, 9, 10] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet16M [0, 3, 5, 6, 7, 8, 9, 10] 3)) ([])) = SixDet16S2_0_3_4_5_6_7_8_9_10Val
  rw [SixDet16S3_0_4_5_6_7_8_9_10, SixDet16S3_0_3_5_6_7_8_9_10]
  all_goals decide +kernel

def typedRow586 : LPoly := [(-1,(0,0,0,1,0,0))]
def typedRow587 : LPoly := [(-19,(0,0,0,1,0,0))]
def typedRow588 : LPoly := [(-1,(0,0,0,0,0,0)),(-144,(0,0,0,1,0,0)),(-1,(1,0,0,1,-1,0))]
def typedRow589 : LPoly := [(-1,(-1,0,0,1,0,0)),(-1,(0,-1,0,1,0,0)),(-1,(0,0,-1,1,0,0)),(-14,(0,0,0,0,0,0)),(-560,(0,0,0,1,0,0)),(-1,(0,0,1,1,0,0)),(-1,(0,1,0,1,0,0)),(1,(1,0,0,0,-1,0)),(-13,(1,0,0,1,-1,0)),(-1,(1,0,0,1,0,0))]
def typedRow590 : LPoly := [(-1,(-1,0,0,0,0,0)),(-10,(-1,0,0,1,0,0)),(-8,(0,-1,0,1,0,0)),(-11,(0,0,-1,1,0,0)),(-1,(0,0,0,0,-1,0)),(-72,(0,0,0,0,0,0)),(-1,(0,0,0,1,-1,0)),(-1198,(0,0,0,1,0,0)),(-11,(0,0,1,1,0,0)),(-8,(0,1,0,1,0,0)),(-1,(1,-1,0,1,-1,0)),(10,(1,0,0,0,-1,0)),(-64,(1,0,0,1,-1,0)),(-10,(1,0,0,1,0,0))]
def typedRow591 : LPoly := [(-1,(-1,-1,0,1,0,0)),(-9,(-1,0,0,0,0,0)),(-34,(-1,0,0,1,0,0)),(-1,(0,-1,-1,1,0,0)),(1,(0,-1,0,0,-1,0)),(-1,(0,-1,0,0,0,0)),(1,(0,-1,0,1,-1,0)),(-21,(0,-1,0,1,0,0)),(-1,(0,0,-1,0,0,0)),(-41,(0,0,-1,1,0,0)),(-8,(0,0,0,0,-1,0)),(-169,(0,0,0,0,0,0)),(-8,(0,0,0,1,-1,0)),(-1407,(0,0,0,1,0,0)),(-1,(0,0,1,0,0,0)),(-41,(0,0,1,1,0,0)),(-1,(0,1,0,0,0,0)),(-21,(0,1,0,1,0,0)),(-1,(0,1,1,1,0,0)),(1,(1,-1,0,0,-1,0))]
def typedRow592 : LPoly := [(-7,(1,-1,0,1,-1,0)),(-1,(1,0,-1,1,-1,0)),(34,(1,0,0,0,-1,0)),(-149,(1,0,0,1,-1,0)),(-34,(1,0,0,1,0,0)),(-1,(1,0,1,1,-1,0)),(-1,(1,1,0,1,0,0))]
def typedRow593 : LPoly := (typedRow591++typedRow592)
def typedRow594 : LPoly := [(-1,(-1,-1,0,0,0,0)),(-4,(-1,-1,0,1,0,0)),(-1,(-1,0,-1,1,0,0)),(-25,(-1,0,0,0,0,0)),(-49,(-1,0,0,1,0,0)),(-1,(-1,0,1,1,0,0)),(-5,(0,-1,-1,1,0,0)),(5,(0,-1,0,0,-1,0)),(-4,(0,-1,0,0,0,0)),(4,(0,-1,0,1,-1,0)),(-21,(0,-1,0,1,0,0)),(-6,(0,0,-1,0,0,0)),(-62,(0,0,-1,1,0,0)),(-20,(0,0,0,0,-1,0)),(-182,(0,0,0,0,0,0)),(-20,(0,0,0,1,-1,0)),(-859,(0,0,0,1,0,0)),(-6,(0,0,1,0,0,0)),(-62,(0,0,1,1,0,0)),(-4,(0,1,0,0,0,0))]
def typedRow595 : LPoly := [(-21,(0,1,0,1,0,0)),(-5,(0,1,1,1,0,0)),(-1,(1,-1,-1,1,-1,0)),(4,(1,-1,0,0,-1,0)),(-16,(1,-1,0,1,-1,0)),(1,(1,0,-1,0,-1,0)),(-6,(1,0,-1,1,-1,0)),(-1,(1,0,-1,1,0,0)),(46,(1,0,0,0,-1,0)),(-166,(1,0,0,1,-1,0)),(-49,(1,0,0,1,0,0)),(1,(1,0,1,0,-1,0)),(-6,(1,0,1,1,-1,0)),(-1,(1,0,1,1,0,0)),(-4,(1,1,0,1,0,0))]
def typedRow596 : LPoly := (typedRow594++typedRow595)
def typedRow597 : LPoly := [(-1,(-1,-1,-1,1,0,0)),(-3,(-1,-1,0,0,0,0)),(-4,(-1,-1,0,1,0,0)),(-1,(-1,0,-1,0,0,0)),(-2,(-1,0,-1,1,0,0)),(-24,(-1,0,0,0,0,0)),(-30,(-1,0,0,1,0,0)),(-1,(-1,0,1,0,0,0)),(-2,(-1,0,1,1,0,0)),(1,(0,-1,-1,0,-1,0)),(-1,(0,-1,-1,0,0,0)),(1,(0,-1,-1,1,-1,0)),(-5,(0,-1,-1,1,0,0)),(7,(0,-1,0,0,-1,0)),(-4,(0,-1,0,0,0,0)),(4,(0,-1,0,1,-1,0)),(-8,(0,-1,0,1,0,0)),(-1,(0,0,-1,0,-1,0)),(-9,(0,0,-1,0,0,0)),(-1,(0,0,-1,1,-1,0))]
def typedRow598 : LPoly := [(-37,(0,0,-1,1,0,0)),(-18,(0,0,0,0,-1,0)),(-79,(0,0,0,0,0,0)),(-18,(0,0,0,1,-1,0)),(-240,(0,0,0,1,0,0)),(-1,(0,0,1,0,-1,0)),(-9,(0,0,1,0,0,0)),(-1,(0,0,1,1,-1,0)),(-37,(0,0,1,1,0,0)),(-4,(0,1,0,0,0,0)),(-8,(0,1,0,1,0,0)),(-1,(0,1,1,0,0,0)),(-5,(0,1,1,1,0,0)),(1,(1,-1,-1,0,-1,0)),(-4,(1,-1,-1,1,-1,0)),(4,(1,-1,0,0,-1,0)),(-13,(1,-1,0,1,-1,0)),(3,(1,0,-1,0,-1,0)),(-10,(1,0,-1,1,-1,0)),(-2,(1,0,-1,1,0,0))]
def typedRow599 : LPoly := [(21,(1,0,0,0,-1,0)),(-78,(1,0,0,1,-1,0)),(-30,(1,0,0,1,0,0)),(3,(1,0,1,0,-1,0)),(-10,(1,0,1,1,-1,0)),(-2,(1,0,1,1,0,0)),(-4,(1,1,0,1,0,0)),(-1,(1,1,1,1,0,0))]
def typedRow600 : LPoly := (typedRow597++(typedRow598++typedRow599))
def typedRow601 : LPoly := [(-1,(-1,-1,-1,0,0,0)),(-1,(-1,-1,-1,1,0,0)),(-1,(-1,-1,0,0,0,0)),(-1,(-1,-1,0,1,0,0)),(-1,(-1,0,-1,0,0,0)),(-1,(-1,0,-1,1,0,0)),(-6,(-1,0,0,0,0,0)),(-6,(-1,0,0,1,0,0)),(-1,(-1,0,1,0,0,0)),(-1,(-1,0,1,1,0,0)),(2,(0,-1,-1,0,-1,0)),(-1,(0,-1,-1,0,0,0)),(1,(0,-1,-1,1,-1,0)),(-1,(0,-1,-1,1,0,0)),(2,(0,-1,0,0,-1,0)),(-1,(0,-1,0,0,0,0)),(1,(0,-1,0,1,-1,0)),(-1,(0,-1,0,1,0,0)),(-1,(0,0,-1,0,-1,0)),(-3,(0,0,-1,0,0,0))]
def typedRow602 : LPoly := [(-1,(0,0,-1,1,-1,0)),(-7,(0,0,-1,1,0,0)),(-5,(0,0,0,0,-1,0)),(-10,(0,0,0,0,0,0)),(-5,(0,0,0,1,-1,0)),(-22,(0,0,0,1,0,0)),(-1,(0,0,1,0,-1,0)),(-3,(0,0,1,0,0,0)),(-1,(0,0,1,1,-1,0)),(-7,(0,0,1,1,0,0)),(-1,(0,1,0,0,0,0)),(-1,(0,1,0,1,0,0)),(-1,(0,1,1,0,0,0)),(-1,(0,1,1,1,0,0)),(1,(1,-1,-1,0,-1,0)),(-3,(1,-1,-1,1,-1,0)),(1,(1,-1,0,0,-1,0)),(-3,(1,-1,0,1,-1,0)),(1,(1,0,-1,0,-1,0)),(-4,(1,0,-1,1,-1,0))]
def typedRow603 : LPoly := [(-1,(1,0,-1,1,0,0)),(2,(1,0,0,0,-1,0)),(-11,(1,0,0,1,-1,0)),(-6,(1,0,0,1,0,0)),(1,(1,0,1,0,-1,0)),(-4,(1,0,1,1,-1,0)),(-1,(1,0,1,1,0,0)),(-1,(1,1,0,1,0,0)),(-1,(1,1,1,1,0,0))]
def typedRow604 : LPoly := (typedRow601++(typedRow602++typedRow603))
def SixDet16S2_1_2_3_4_6_7_8_9_10Val : UPoly := [(1,typedRow586),(2,typedRow587),(3,typedRow588),(4,typedRow589),(5,typedRow590),(6,typedRow593),(7,typedRow596),(8,typedRow600),(9,typedRow604)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S2_1_2_3_4_6_7_8_9_10 : detFuel 9 SixDet16M [1, 2, 3, 4, 6, 7, 8, 9, 10] 2 = SixDet16S2_1_2_3_4_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet16M [2, 3, 4, 6, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.diag 2) (detFuel 8 SixDet16M [1, 3, 4, 6, 7, 8, 9, 10] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet16M [1, 2, 4, 6, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet16M [1, 2, 3, 6, 7, 8, 9, 10] 3))) ([])))) = SixDet16S2_1_2_3_4_6_7_8_9_10Val
  rw [SixDet16S3_2_3_4_6_7_8_9_10, SixDet16S3_1_3_4_6_7_8_9_10, SixDet16S3_1_2_4_6_7_8_9_10, SixDet16S3_1_2_3_6_7_8_9_10]
  all_goals decide +kernel

def typedRow605 : LPoly := [(1,(0,0,0,1,0,0))]
def typedRow606 : LPoly := [(-1,(0,0,0,0,0,0)),(19,(0,0,0,1,0,0))]
def typedRow607 : LPoly := [(1,(-1,0,0,1,1,0)),(-17,(0,0,0,0,0,0)),(147,(0,0,0,1,0,0))]
def typedRow608 : LPoly := [(-1,(-1,0,0,0,0,0)),(13,(-1,0,0,1,1,0)),(1,(0,-1,0,1,0,0)),(1,(0,0,-1,1,0,0)),(-113,(0,0,0,0,0,0)),(600,(0,0,0,1,0,0)),(1,(0,0,1,1,0,0)),(1,(0,1,0,1,0,0))]
def typedRow609 : LPoly := [(-12,(-1,0,0,0,0,0)),(64,(-1,0,0,1,1,0)),(1,(-1,1,0,1,1,0)),(-1,(0,-1,0,0,0,0)),(9,(0,-1,0,1,0,0)),(-1,(0,0,-1,0,0,0)),(11,(0,0,-1,1,0,0)),(-374,(0,0,0,0,0,0)),(1396,(0,0,0,1,0,0)),(1,(0,0,0,1,1,0)),(-1,(0,0,1,0,0,0)),(11,(0,0,1,1,0,0)),(-1,(0,1,0,0,0,0)),(9,(0,1,0,1,0,0))]
def typedRow610 : LPoly := [(-1,(-1,-1,0,0,0,0)),(1,(-1,0,-1,1,1,0)),(-51,(-1,0,0,0,0,0)),(149,(-1,0,0,1,1,0)),(1,(-1,0,1,1,1,0)),(7,(-1,1,0,1,1,0)),(1,(0,-1,-1,1,0,0)),(-7,(0,-1,0,0,0,0)),(30,(0,-1,0,1,0,0)),(-9,(0,0,-1,0,0,0)),(44,(0,0,-1,1,0,0)),(-1,(0,0,0,0,-1,0)),(-647,(0,0,0,0,0,0)),(1862,(0,0,0,1,0,0)),(8,(0,0,0,1,1,0)),(-9,(0,0,1,0,0,0)),(44,(0,0,1,1,0,0)),(-7,(0,1,0,0,0,0)),(30,(0,1,0,1,0,0)),(-1,(0,1,0,1,1,0))]
def typedRow611 : LPoly := [(1,(0,1,1,1,0,0))]
def typedRow612 : LPoly := (typedRow610++typedRow611)
def typedRow613 : LPoly := [(-6,(-1,-1,0,0,0,0)),(-1,(-1,0,-1,0,0,0)),(6,(-1,0,-1,1,1,0)),(-92,(-1,0,0,0,0,0)),(166,(-1,0,0,1,1,0)),(-1,(-1,0,1,0,0,0)),(6,(-1,0,1,1,1,0)),(16,(-1,1,0,1,1,0)),(1,(-1,1,1,1,1,0)),(-1,(0,-1,-1,0,0,0)),(6,(0,-1,-1,1,0,0)),(1,(0,-1,0,0,-1,0)),(-16,(0,-1,0,0,0,0)),(45,(0,-1,0,1,0,0)),(-26,(0,0,-1,0,0,0)),(78,(0,0,-1,1,0,0)),(-7,(0,0,0,0,-1,0)),(-559,(0,0,0,0,0,0)),(1354,(0,0,0,1,0,0)),(20,(0,0,0,1,1,0))]
def typedRow614 : LPoly := [(-26,(0,0,1,0,0,0)),(78,(0,0,1,1,0,0)),(-16,(0,1,0,0,0,0)),(45,(0,1,0,1,0,0)),(-4,(0,1,0,1,1,0)),(-1,(0,1,1,0,0,0)),(6,(0,1,1,1,0,0))]
def typedRow615 : LPoly := (typedRow613++typedRow614)
def typedRow616 : LPoly := [(-1,(-1,-1,-1,0,0,0)),(-10,(-1,-1,0,0,0,0)),(-4,(-1,0,-1,0,0,0)),(10,(-1,0,-1,1,1,0)),(-65,(-1,0,0,0,0,0)),(78,(-1,0,0,1,1,0)),(-4,(-1,0,1,0,0,0)),(10,(-1,0,1,1,1,0)),(13,(-1,1,0,1,1,0)),(4,(-1,1,1,1,1,0)),(-4,(0,-1,-1,0,0,0)),(11,(0,-1,-1,1,0,0)),(3,(0,-1,0,0,-1,0)),(-13,(0,-1,0,0,0,0)),(29,(0,-1,0,1,0,0)),(-26,(0,0,-1,0,0,0)),(59,(0,0,-1,1,0,0)),(1,(0,0,-1,1,1,0)),(-13,(0,0,0,0,-1,0)),(-208,(0,0,0,0,0,0))]
def typedRow617 : LPoly := [(472,(0,0,0,1,0,0)),(18,(0,0,0,1,1,0)),(-26,(0,0,1,0,0,0)),(59,(0,0,1,1,0,0)),(1,(0,0,1,1,1,0)),(-13,(0,1,0,0,0,0)),(29,(0,1,0,1,0,0)),(-4,(0,1,0,1,1,0)),(-4,(0,1,1,0,0,0)),(11,(0,1,1,1,0,0)),(-1,(0,1,1,1,1,0))]
def typedRow618 : LPoly := (typedRow616++typedRow617)
def typedRow619 : LPoly := [(-3,(-1,-1,-1,0,0,0)),(-3,(-1,-1,0,0,0,0)),(-2,(-1,0,-1,0,0,0)),(4,(-1,0,-1,1,1,0)),(-13,(-1,0,0,0,0,0)),(11,(-1,0,0,1,1,0)),(-2,(-1,0,1,0,0,0)),(4,(-1,0,1,1,1,0)),(3,(-1,1,0,1,1,0)),(3,(-1,1,1,1,1,0)),(1,(0,-1,-1,0,-1,0)),(-3,(0,-1,-1,0,0,0)),(6,(0,-1,-1,1,0,0)),(1,(0,-1,0,0,-1,0)),(-3,(0,-1,0,0,0,0)),(6,(0,-1,0,1,0,0)),(-1,(0,0,-1,0,-1,0)),(-7,(0,0,-1,0,0,0)),(15,(0,0,-1,1,0,0)),(1,(0,0,-1,1,1,0))]
def typedRow620 : LPoly := [(-5,(0,0,0,0,-1,0)),(-23,(0,0,0,0,0,0)),(56,(0,0,0,1,0,0)),(5,(0,0,0,1,1,0)),(-1,(0,0,1,0,-1,0)),(-7,(0,0,1,0,0,0)),(15,(0,0,1,1,0,0)),(1,(0,0,1,1,1,0)),(-3,(0,1,0,0,0,0)),(6,(0,1,0,1,0,0)),(-1,(0,1,0,1,1,0)),(-3,(0,1,1,0,0,0)),(6,(0,1,1,1,0,0)),(-1,(0,1,1,1,1,0))]
def typedRow621 : LPoly := (typedRow619++typedRow620)
def SixDet16S2_1_2_3_5_6_7_8_9_10Val : UPoly := [(1,typedRow605),(2,typedRow606),(3,typedRow607),(4,typedRow608),(5,typedRow609),(6,typedRow612),(7,typedRow615),(8,typedRow618),(9,typedRow621)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S2_1_2_3_5_6_7_8_9_10 : detFuel 9 SixDet16M [1, 2, 3, 5, 6, 7, 8, 9, 10] 2 = SixDet16S2_1_2_3_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet16M [2, 3, 5, 6, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.diag 2) (detFuel 8 SixDet16M [1, 3, 5, 6, 7, 8, 9, 10] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet16M [1, 2, 5, 6, 7, 8, 9, 10] 3)) ([]))) = SixDet16S2_1_2_3_5_6_7_8_9_10Val
  rw [SixDet16S3_2_3_5_6_7_8_9_10, SixDet16S3_1_3_5_6_7_8_9_10, SixDet16S3_1_2_5_6_7_8_9_10]
  all_goals decide +kernel

def typedRow622 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow623 : LPoly := [(21,(0,0,0,0,0,0)),(-1,(0,0,0,1,0,0))]
def typedRow624 : LPoly := [(179,(0,0,0,0,0,0)),(-16,(0,0,0,1,0,0))]
def typedRow625 : LPoly := [(1,(-1,0,0,0,0,0)),(1,(-1,0,0,0,1,0)),(-1,(-1,0,0,1,1,0)),(1,(0,-1,0,0,0,0)),(1,(0,0,-1,0,0,0)),(800,(0,0,0,0,0,0)),(-99,(0,0,0,1,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,0)),(1,(1,0,0,0,-1,0)),(1,(1,0,0,0,0,0)),(-1,(1,0,0,1,0,0))]
def typedRow626 : LPoly := [(12,(-1,0,0,0,0,0)),(11,(-1,0,0,0,1,0)),(-10,(-1,0,0,1,1,0)),(10,(0,-1,0,0,0,0)),(-1,(0,-1,0,1,0,0)),(13,(0,0,-1,0,0,0)),(-1,(0,0,-1,1,0,0)),(2018,(0,0,0,0,0,0)),(-302,(0,0,0,1,0,0)),(1,(0,0,0,1,1,0)),(13,(0,0,1,0,0,0)),(-1,(0,0,1,1,0,0)),(10,(0,1,0,0,0,0)),(-1,(0,1,0,1,0,0)),(11,(1,0,0,0,-1,0)),(12,(1,0,0,0,0,0)),(-11,(1,0,0,1,0,0))]
def typedRow627 : LPoly := [(1,(-1,-1,0,0,0,0)),(51,(-1,0,0,0,0,0)),(43,(-1,0,0,0,1,0)),(-34,(-1,0,0,1,1,0)),(1,(-1,1,0,0,1,0)),(-1,(-1,1,0,1,1,0)),(1,(0,-1,-1,0,0,0)),(36,(0,-1,0,0,0,0)),(-6,(0,-1,0,1,0,0)),(60,(0,0,-1,0,0,0)),(-8,(0,0,-1,1,0,0)),(1,(0,0,0,0,-1,0)),(2873,(0,0,0,0,0,0)),(1,(0,0,0,0,1,0)),(-478,(0,0,0,1,0,0)),(7,(0,0,0,1,1,0)),(60,(0,0,1,0,0,0)),(-8,(0,0,1,1,0,0)),(36,(0,1,0,0,0,0)),(-6,(0,1,0,1,0,0))]
def typedRow628 : LPoly := [(-1,(0,1,0,1,1,0)),(1,(0,1,1,0,0,0)),(1,(1,-1,0,0,-1,0)),(43,(1,0,0,0,-1,0)),(51,(1,0,0,0,0,0)),(-42,(1,0,0,1,0,0)),(1,(1,1,0,0,0,0)),(-1,(1,1,0,1,0,0))]
def typedRow629 : LPoly := (typedRow627++typedRow628)
def typedRow630 : LPoly := [(6,(-1,-1,0,0,0,0)),(1,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,1,0)),(-1,(-1,0,-1,1,1,0)),(92,(-1,0,0,0,0,0)),(72,(-1,0,0,0,1,0)),(-46,(-1,0,0,1,1,0)),(1,(-1,0,1,0,0,0)),(1,(-1,0,1,0,1,0)),(-1,(-1,0,1,1,1,0)),(5,(-1,1,0,0,1,0)),(-4,(-1,1,0,1,1,0)),(7,(0,-1,-1,0,0,0)),(-1,(0,-1,-1,1,0,0)),(-1,(0,-1,0,0,-1,0)),(56,(0,-1,0,0,0,0)),(-12,(0,-1,0,1,0,0)),(119,(0,0,-1,0,0,0)),(-20,(0,0,-1,1,0,0)),(7,(0,0,0,0,-1,0))]
def typedRow631 : LPoly := [(2175,(0,0,0,0,0,0)),(7,(0,0,0,0,1,0)),(-377,(0,0,0,1,0,0)),(13,(0,0,0,1,1,0)),(119,(0,0,1,0,0,0)),(-20,(0,0,1,1,0,0)),(56,(0,1,0,0,0,0)),(-1,(0,1,0,0,1,0)),(-12,(0,1,0,1,0,0)),(-4,(0,1,0,1,1,0)),(7,(0,1,1,0,0,0)),(-1,(0,1,1,1,0,0)),(5,(1,-1,0,0,-1,0)),(1,(1,0,-1,0,-1,0)),(1,(1,0,-1,0,0,0)),(-1,(1,0,-1,1,0,0)),(72,(1,0,0,0,-1,0)),(92,(1,0,0,0,0,0)),(-67,(1,0,0,1,0,0)),(1,(1,0,1,0,-1,0))]
def typedRow632 : LPoly := [(1,(1,0,1,0,0,0)),(-1,(1,0,1,1,0,0)),(6,(1,1,0,0,0,0)),(-5,(1,1,0,1,0,0))]
def typedRow633 : LPoly := (typedRow630++(typedRow631++typedRow632))
def typedRow634 : LPoly := [(1,(-1,-1,-1,0,0,0)),(10,(-1,-1,0,0,0,0)),(4,(-1,0,-1,0,0,0)),(4,(-1,0,-1,0,1,0)),(-3,(-1,0,-1,1,1,0)),(65,(-1,0,0,0,0,0)),(48,(-1,0,0,0,1,0)),(-21,(-1,0,0,1,1,0)),(4,(-1,0,1,0,0,0)),(4,(-1,0,1,0,1,0)),(-3,(-1,0,1,1,1,0)),(7,(-1,1,0,0,1,0)),(-4,(-1,1,0,1,1,0)),(1,(-1,1,1,0,1,0)),(-1,(-1,1,1,1,1,0)),(14,(0,-1,-1,0,0,0)),(-3,(0,-1,-1,1,0,0)),(-3,(0,-1,0,0,-1,0)),(35,(0,-1,0,0,0,0)),(-9,(0,-1,0,1,0,0))]
def typedRow635 : LPoly := [(96,(0,0,-1,0,0,0)),(-17,(0,0,-1,1,0,0)),(1,(0,0,-1,1,1,0)),(13,(0,0,0,0,-1,0)),(760,(0,0,0,0,0,0)),(13,(0,0,0,0,1,0)),(-129,(0,0,0,1,0,0)),(5,(0,0,0,1,1,0)),(96,(0,0,1,0,0,0)),(-17,(0,0,1,1,0,0)),(1,(0,0,1,1,1,0)),(35,(0,1,0,0,0,0)),(-3,(0,1,0,0,1,0)),(-9,(0,1,0,1,0,0)),(-4,(0,1,0,1,1,0)),(14,(0,1,1,0,0,0)),(-3,(0,1,1,1,0,0)),(-1,(0,1,1,1,1,0)),(1,(1,-1,-1,0,-1,0)),(7,(1,-1,0,0,-1,0))]
def typedRow636 : LPoly := [(4,(1,0,-1,0,-1,0)),(4,(1,0,-1,0,0,0)),(-3,(1,0,-1,1,0,0)),(48,(1,0,0,0,-1,0)),(65,(1,0,0,0,0,0)),(-41,(1,0,0,1,0,0)),(4,(1,0,1,0,-1,0)),(4,(1,0,1,0,0,0)),(-3,(1,0,1,1,0,0)),(10,(1,1,0,0,0,0)),(-7,(1,1,0,1,0,0)),(1,(1,1,1,0,0,0)),(-1,(1,1,1,1,0,0))]
def typedRow637 : LPoly := (typedRow634++(typedRow635++typedRow636))
def typedRow638 : LPoly := [(3,(-1,-1,-1,0,0,0)),(3,(-1,-1,0,0,0,0)),(2,(-1,0,-1,0,0,0)),(3,(-1,0,-1,0,1,0)),(-1,(-1,0,-1,1,1,0)),(13,(-1,0,0,0,0,0)),(9,(-1,0,0,0,1,0)),(-2,(-1,0,0,1,1,0)),(2,(-1,0,1,0,0,0)),(3,(-1,0,1,0,1,0)),(-1,(-1,0,1,1,1,0)),(2,(-1,1,0,0,1,0)),(-1,(-1,1,0,1,1,0)),(2,(-1,1,1,0,1,0)),(-1,(-1,1,1,1,1,0)),(-1,(0,-1,-1,0,-1,0)),(7,(0,-1,-1,0,0,0)),(-2,(0,-1,-1,1,0,0)),(-1,(0,-1,0,0,-1,0)),(7,(0,-1,0,0,0,0))]
def typedRow639 : LPoly := [(-2,(0,-1,0,1,0,0)),(1,(0,0,-1,0,-1,0)),(24,(0,0,-1,0,0,0)),(1,(0,0,-1,0,1,0)),(-4,(0,0,-1,1,0,0)),(5,(0,0,0,0,-1,0)),(87,(0,0,0,0,0,0)),(5,(0,0,0,0,1,0)),(-13,(0,0,0,1,0,0)),(1,(0,0,1,0,-1,0)),(24,(0,0,1,0,0,0)),(1,(0,0,1,0,1,0)),(-4,(0,0,1,1,0,0)),(7,(0,1,0,0,0,0)),(-1,(0,1,0,0,1,0)),(-2,(0,1,0,1,0,0)),(-1,(0,1,0,1,1,0)),(7,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0)),(-2,(0,1,1,1,0,0))]
def typedRow640 : LPoly := [(-1,(0,1,1,1,1,0)),(2,(1,-1,-1,0,-1,0)),(2,(1,-1,0,0,-1,0)),(3,(1,0,-1,0,-1,0)),(2,(1,0,-1,0,0,0)),(-1,(1,0,-1,1,0,0)),(9,(1,0,0,0,-1,0)),(13,(1,0,0,0,0,0)),(-7,(1,0,0,1,0,0)),(3,(1,0,1,0,-1,0)),(2,(1,0,1,0,0,0)),(-1,(1,0,1,1,0,0)),(3,(1,1,0,0,0,0)),(-2,(1,1,0,1,0,0)),(3,(1,1,1,0,0,0)),(-2,(1,1,1,1,0,0))]
def typedRow641 : LPoly := (typedRow638++(typedRow639++typedRow640))
def SixDet16S2_1_3_4_5_6_7_8_9_10Val : UPoly := [(1,typedRow622),(2,typedRow623),(3,typedRow624),(4,typedRow625),(5,typedRow626),(6,typedRow629),(7,typedRow633),(8,typedRow637),(9,typedRow641)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S2_1_3_4_5_6_7_8_9_10 : detFuel 9 SixDet16M [1, 3, 4, 5, 6, 7, 8, 9, 10] 2 = SixDet16S2_1_3_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet16M [3, 4, 5, 6, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet16M [1, 4, 5, 6, 7, 8, 9, 10] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet16M [1, 3, 5, 6, 7, 8, 9, 10] 3)) ([]))) = SixDet16S2_1_3_4_5_6_7_8_9_10Val
  rw [SixDet16S3_3_4_5_6_7_8_9_10, SixDet16S3_1_4_5_6_7_8_9_10, SixDet16S3_1_3_5_6_7_8_9_10]
  all_goals decide +kernel

def typedRow642 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow643 : LPoly := [(23,(0,0,0,0,0,0))]
def typedRow644 : LPoly := [(219,(0,0,0,0,0,0))]
def typedRow645 : LPoly := [(1,(-1,0,0,0,0,0)),(1,(-1,0,0,0,1,0)),(1,(0,-1,0,0,0,0)),(1,(0,0,-1,0,0,0)),(1123,(0,0,0,0,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,0)),(1,(1,0,0,0,-1,0)),(1,(1,0,0,0,0,0))]
def typedRow646 : LPoly := [(13,(-1,0,0,0,0,0)),(13,(-1,0,0,0,1,0)),(12,(0,-1,0,0,0,0)),(15,(0,0,-1,0,0,0)),(3378,(0,0,0,0,0,0)),(15,(0,0,1,0,0,0)),(12,(0,1,0,0,0,0)),(13,(1,0,0,0,-1,0)),(13,(1,0,0,0,0,0))]
def typedRow647 : LPoly := [(1,(-1,-1,0,0,0,0)),(63,(-1,0,0,0,0,0)),(64,(-1,0,0,0,1,0)),(1,(-1,1,0,0,1,0)),(1,(0,-1,-1,0,0,0)),(54,(0,-1,0,0,0,0)),(84,(0,0,-1,0,0,0)),(1,(0,0,0,0,-1,0)),(6087,(0,0,0,0,0,0)),(1,(0,0,0,0,1,0)),(84,(0,0,1,0,0,0)),(54,(0,1,0,0,0,0)),(1,(0,1,1,0,0,0)),(1,(1,-1,0,0,-1,0)),(64,(1,0,0,0,-1,0)),(63,(1,0,0,0,0,0)),(1,(1,1,0,0,0,0))]
def typedRow648 : LPoly := [(7,(-1,-1,0,0,0,0)),(1,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,1,0)),(143,(-1,0,0,0,0,0)),(149,(-1,0,0,0,1,0)),(1,(-1,0,1,0,0,0)),(1,(-1,0,1,0,1,0)),(7,(-1,1,0,0,1,0)),(9,(0,-1,-1,0,0,0)),(-1,(0,-1,0,0,-1,0)),(114,(0,-1,0,0,0,0)),(220,(0,0,-1,0,0,0)),(8,(0,0,0,0,-1,0)),(6441,(0,0,0,0,0,0)),(8,(0,0,0,0,1,0)),(220,(0,0,1,0,0,0)),(114,(0,1,0,0,0,0)),(-1,(0,1,0,0,1,0)),(9,(0,1,1,0,0,0)),(7,(1,-1,0,0,-1,0))]
def typedRow649 : LPoly := [(1,(1,0,-1,0,-1,0)),(1,(1,0,-1,0,0,0)),(149,(1,0,0,0,-1,0)),(143,(1,0,0,0,0,0)),(1,(1,0,1,0,-1,0)),(1,(1,0,1,0,0,0)),(7,(1,1,0,0,0,0))]
def typedRow650 : LPoly := (typedRow648++typedRow649)
def typedRow651 : LPoly := [(1,(-1,-1,-1,0,0,0)),(16,(-1,-1,0,0,0,0)),(5,(-1,0,-1,0,0,0)),(6,(-1,0,-1,0,1,0)),(157,(-1,0,0,0,0,0)),(166,(-1,0,0,0,1,0)),(5,(-1,0,1,0,0,0)),(6,(-1,0,1,0,1,0)),(16,(-1,1,0,0,1,0)),(1,(-1,1,1,0,1,0)),(26,(0,-1,-1,0,0,0)),(-4,(0,-1,0,0,-1,0)),(116,(0,-1,0,0,0,0)),(276,(0,0,-1,0,0,0)),(20,(0,0,0,0,-1,0)),(3763,(0,0,0,0,0,0)),(20,(0,0,0,0,1,0)),(276,(0,0,1,0,0,0)),(116,(0,1,0,0,0,0)),(-4,(0,1,0,0,1,0))]
def typedRow652 : LPoly := [(26,(0,1,1,0,0,0)),(1,(1,-1,-1,0,-1,0)),(16,(1,-1,0,0,-1,0)),(6,(1,0,-1,0,-1,0)),(5,(1,0,-1,0,0,0)),(166,(1,0,0,0,-1,0)),(157,(1,0,0,0,0,0)),(6,(1,0,1,0,-1,0)),(5,(1,0,1,0,0,0)),(16,(1,1,0,0,0,0)),(1,(1,1,1,0,0,0))]
def typedRow653 : LPoly := (typedRow651++typedRow652)
def typedRow654 : LPoly := [(4,(-1,-1,-1,0,0,0)),(13,(-1,-1,0,0,0,0)),(6,(-1,0,-1,0,0,0)),(10,(-1,0,-1,0,1,0)),(78,(-1,0,0,0,0,0)),(78,(-1,0,0,0,1,0)),(6,(-1,0,1,0,0,0)),(10,(-1,0,1,0,1,0)),(13,(-1,1,0,0,1,0)),(4,(-1,1,1,0,1,0)),(-1,(0,-1,-1,0,-1,0)),(27,(0,-1,-1,0,0,0)),(-4,(0,-1,0,0,-1,0)),(54,(0,-1,0,0,0,0)),(1,(0,0,-1,0,-1,0)),(154,(0,0,-1,0,0,0)),(1,(0,0,-1,0,1,0)),(18,(0,0,0,0,-1,0)),(1064,(0,0,0,0,0,0)),(18,(0,0,0,0,1,0))]
def typedRow655 : LPoly := [(1,(0,0,1,0,-1,0)),(154,(0,0,1,0,0,0)),(1,(0,0,1,0,1,0)),(54,(0,1,0,0,0,0)),(-4,(0,1,0,0,1,0)),(27,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0)),(4,(1,-1,-1,0,-1,0)),(13,(1,-1,0,0,-1,0)),(10,(1,0,-1,0,-1,0)),(6,(1,0,-1,0,0,0)),(78,(1,0,0,0,-1,0)),(78,(1,0,0,0,0,0)),(10,(1,0,1,0,-1,0)),(6,(1,0,1,0,0,0)),(13,(1,1,0,0,0,0)),(4,(1,1,1,0,0,0))]
def typedRow656 : LPoly := (typedRow654++typedRow655)
def typedRow657 : LPoly := [(3,(-1,-1,-1,0,0,0)),(3,(-1,-1,0,0,0,0)),(2,(-1,0,-1,0,0,0)),(4,(-1,0,-1,0,1,0)),(13,(-1,0,0,0,0,0)),(11,(-1,0,0,0,1,0)),(2,(-1,0,1,0,0,0)),(4,(-1,0,1,0,1,0)),(3,(-1,1,0,0,1,0)),(3,(-1,1,1,0,1,0)),(-1,(0,-1,-1,0,-1,0)),(9,(0,-1,-1,0,0,0)),(-1,(0,-1,0,0,-1,0)),(9,(0,-1,0,0,0,0)),(1,(0,0,-1,0,-1,0)),(30,(0,0,-1,0,0,0)),(1,(0,0,-1,0,1,0)),(5,(0,0,0,0,-1,0)),(104,(0,0,0,0,0,0)),(5,(0,0,0,0,1,0))]
def typedRow658 : LPoly := [(1,(0,0,1,0,-1,0)),(30,(0,0,1,0,0,0)),(1,(0,0,1,0,1,0)),(9,(0,1,0,0,0,0)),(-1,(0,1,0,0,1,0)),(9,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0)),(3,(1,-1,-1,0,-1,0)),(3,(1,-1,0,0,-1,0)),(4,(1,0,-1,0,-1,0)),(2,(1,0,-1,0,0,0)),(11,(1,0,0,0,-1,0)),(13,(1,0,0,0,0,0)),(4,(1,0,1,0,-1,0)),(2,(1,0,1,0,0,0)),(3,(1,1,0,0,0,0)),(3,(1,1,1,0,0,0))]
def typedRow659 : LPoly := (typedRow657++typedRow658)
def SixDet16S2_2_3_4_5_6_7_8_9_10Val : UPoly := [(0,typedRow642),(1,typedRow643),(2,typedRow644),(3,typedRow645),(4,typedRow646),(5,typedRow647),(6,typedRow650),(7,typedRow653),(8,typedRow656),(9,typedRow659)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S2_2_3_4_5_6_7_8_9_10 : detFuel 9 SixDet16M [2, 3, 4, 5, 6, 7, 8, 9, 10] 2 = SixDet16S2_2_3_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.diag 2) (detFuel 8 SixDet16M [3, 4, 5, 6, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet16M [2, 4, 5, 6, 7, 8, 9, 10] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet16M [2, 3, 5, 6, 7, 8, 9, 10] 3)) ([]))) = SixDet16S2_2_3_4_5_6_7_8_9_10Val
  rw [SixDet16S3_3_4_5_6_7_8_9_10, SixDet16S3_2_4_5_6_7_8_9_10, SixDet16S3_2_3_5_6_7_8_9_10]
  all_goals decide +kernel

def typedRow660 : LPoly := [(1,(0,0,0,0,0,1))]
def typedRow661 : LPoly := [(23,(0,0,0,0,0,1)),(-1,(0,0,0,1,0,0))]
def typedRow662 : LPoly := [(219,(0,0,0,0,0,1)),(-19,(0,0,0,1,0,0))]
def typedRow663 : LPoly := [(1,(-1,0,0,0,0,1)),(1,(0,-1,0,0,0,1)),(1,(0,0,-1,0,0,1)),(1,(0,0,0,-1,0,1)),(-1,(0,0,0,0,0,0)),(1122,(0,0,0,0,0,1)),(-144,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(1,(0,0,1,0,0,1)),(1,(0,1,0,0,0,1)),(1,(1,0,0,0,0,1)),(-1,(1,0,0,1,-1,0))]
def typedRow664 : LPoly := [(13,(-1,0,0,0,0,1)),(-1,(-1,0,0,1,0,0)),(12,(0,-1,0,0,0,1)),(-1,(0,-1,0,1,0,0)),(15,(0,0,-1,0,0,1)),(-1,(0,0,-1,1,0,0)),(14,(0,0,0,-1,0,1)),(-14,(0,0,0,0,0,0)),(3365,(0,0,0,0,0,1)),(-560,(0,0,0,1,0,0)),(14,(0,0,0,1,0,1)),(15,(0,0,1,0,0,1)),(-1,(0,0,1,1,0,0)),(12,(0,1,0,0,0,1)),(-1,(0,1,0,1,0,0)),(1,(1,0,0,0,-1,0)),(13,(1,0,0,0,0,1)),(-13,(1,0,0,1,-1,0)),(-1,(1,0,0,1,0,0))]
def typedRow665 : LPoly := [(1,(-1,-1,0,0,0,1)),(1,(-1,0,0,-1,0,1)),(-1,(-1,0,0,0,0,0)),(63,(-1,0,0,0,0,1)),(-10,(-1,0,0,1,0,0)),(1,(0,-1,-1,0,0,1)),(53,(0,-1,0,0,0,1)),(-8,(0,-1,0,1,0,0)),(84,(0,0,-1,0,0,1)),(-11,(0,0,-1,1,0,0)),(72,(0,0,0,-1,0,1)),(-1,(0,0,0,0,-1,0)),(-72,(0,0,0,0,0,0)),(6023,(0,0,0,0,0,1)),(-1,(0,0,0,1,-1,0)),(-1198,(0,0,0,1,0,0)),(72,(0,0,0,1,0,1)),(84,(0,0,1,0,0,1)),(-11,(0,0,1,1,0,0)),(53,(0,1,0,0,0,1))]
def typedRow666 : LPoly := [(-8,(0,1,0,1,0,0)),(1,(0,1,1,0,0,1)),(-1,(1,-1,0,1,-1,0)),(10,(1,0,0,0,-1,0)),(63,(1,0,0,0,0,1)),(-64,(1,0,0,1,-1,0)),(-10,(1,0,0,1,0,0)),(1,(1,0,0,1,0,1)),(1,(1,1,0,0,0,1))]
def typedRow667 : LPoly := (typedRow665++typedRow666)
def typedRow668 : LPoly := [(7,(-1,-1,0,0,0,1)),(-1,(-1,-1,0,1,0,0)),(1,(-1,0,-1,0,0,1)),(9,(-1,0,0,-1,0,1)),(-9,(-1,0,0,0,0,0)),(142,(-1,0,0,0,0,1)),(-34,(-1,0,0,1,0,0)),(1,(-1,0,1,0,0,1)),(9,(0,-1,-1,0,0,1)),(-1,(0,-1,-1,1,0,0)),(1,(0,-1,0,-1,0,1)),(1,(0,-1,0,0,-1,0)),(-1,(0,-1,0,0,0,0)),(107,(0,-1,0,0,0,1)),(1,(0,-1,0,1,-1,0)),(-21,(0,-1,0,1,0,0)),(1,(0,-1,0,1,0,1)),(1,(0,0,-1,-1,0,1)),(-1,(0,0,-1,0,0,0)),(220,(0,0,-1,0,0,1))]
def typedRow669 : LPoly := [(-41,(0,0,-1,1,0,0)),(1,(0,0,-1,1,0,1)),(169,(0,0,0,-1,0,1)),(-8,(0,0,0,0,-1,0)),(-169,(0,0,0,0,0,0)),(6293,(0,0,0,0,0,1)),(-8,(0,0,0,1,-1,0)),(-1407,(0,0,0,1,0,0)),(169,(0,0,0,1,0,1)),(1,(0,0,1,-1,0,1)),(-1,(0,0,1,0,0,0)),(220,(0,0,1,0,0,1)),(-41,(0,0,1,1,0,0)),(1,(0,0,1,1,0,1)),(1,(0,1,0,-1,0,1)),(-1,(0,1,0,0,0,0)),(107,(0,1,0,0,0,1)),(-21,(0,1,0,1,0,0)),(1,(0,1,0,1,0,1)),(9,(0,1,1,0,0,1))]
def typedRow670 : LPoly := [(-1,(0,1,1,1,0,0)),(1,(1,-1,0,0,-1,0)),(-7,(1,-1,0,1,-1,0)),(1,(1,0,-1,0,0,1)),(-1,(1,0,-1,1,-1,0)),(34,(1,0,0,0,-1,0)),(142,(1,0,0,0,0,1)),(-149,(1,0,0,1,-1,0)),(-34,(1,0,0,1,0,0)),(9,(1,0,0,1,0,1)),(1,(1,0,1,0,0,1)),(-1,(1,0,1,1,-1,0)),(7,(1,1,0,0,0,1)),(-1,(1,1,0,1,0,0))]
def typedRow671 : LPoly := (typedRow668++(typedRow669++typedRow670))
def typedRow672 : LPoly := [(1,(-1,-1,-1,0,0,1)),(1,(-1,-1,0,-1,0,1)),(-1,(-1,-1,0,0,0,0)),(15,(-1,-1,0,0,0,1)),(-4,(-1,-1,0,1,0,0)),(5,(-1,0,-1,0,0,1)),(-1,(-1,0,-1,1,0,0)),(25,(-1,0,0,-1,0,1)),(-25,(-1,0,0,0,0,0)),(152,(-1,0,0,0,0,1)),(-49,(-1,0,0,1,0,0)),(5,(-1,0,1,0,0,1)),(-1,(-1,0,1,1,0,0)),(25,(0,-1,-1,0,0,1)),(-5,(0,-1,-1,1,0,0)),(4,(0,-1,0,-1,0,1)),(5,(0,-1,0,0,-1,0)),(-4,(0,-1,0,0,0,0)),(100,(0,-1,0,0,0,1)),(4,(0,-1,0,1,-1,0))]
def typedRow673 : LPoly := [(-21,(0,-1,0,1,0,0)),(4,(0,-1,0,1,0,1)),(6,(0,0,-1,-1,0,1)),(-6,(0,0,-1,0,0,0)),(276,(0,0,-1,0,0,1)),(-62,(0,0,-1,1,0,0)),(6,(0,0,-1,1,0,1)),(182,(0,0,0,-1,0,1)),(-20,(0,0,0,0,-1,0)),(-182,(0,0,0,0,0,0)),(3603,(0,0,0,0,0,1)),(-20,(0,0,0,1,-1,0)),(-859,(0,0,0,1,0,0)),(182,(0,0,0,1,0,1)),(6,(0,0,1,-1,0,1)),(-6,(0,0,1,0,0,0)),(276,(0,0,1,0,0,1)),(-62,(0,0,1,1,0,0)),(6,(0,0,1,1,0,1)),(4,(0,1,0,-1,0,1))]
def typedRow674 : LPoly := [(-4,(0,1,0,0,0,0)),(100,(0,1,0,0,0,1)),(-21,(0,1,0,1,0,0)),(4,(0,1,0,1,0,1)),(25,(0,1,1,0,0,1)),(-5,(0,1,1,1,0,0)),(-1,(1,-1,-1,1,-1,0)),(4,(1,-1,0,0,-1,0)),(-16,(1,-1,0,1,-1,0)),(1,(1,0,-1,0,-1,0)),(5,(1,0,-1,0,0,1)),(-6,(1,0,-1,1,-1,0)),(-1,(1,0,-1,1,0,0)),(46,(1,0,0,0,-1,0)),(152,(1,0,0,0,0,1)),(-166,(1,0,0,1,-1,0)),(-49,(1,0,0,1,0,0)),(25,(1,0,0,1,0,1)),(1,(1,0,1,0,-1,0)),(5,(1,0,1,0,0,1))]
def typedRow675 : LPoly := [(-6,(1,0,1,1,-1,0)),(-1,(1,0,1,1,0,0)),(15,(1,1,0,0,0,1)),(-4,(1,1,0,1,0,0)),(1,(1,1,0,1,0,1)),(1,(1,1,1,0,0,1))]
def typedRow676 : LPoly := ((typedRow672++typedRow673)++(typedRow674++typedRow675))
def typedRow677 : LPoly := [(4,(-1,-1,-1,0,0,1)),(-1,(-1,-1,-1,1,0,0)),(3,(-1,-1,0,-1,0,1)),(-3,(-1,-1,0,0,0,0)),(10,(-1,-1,0,0,0,1)),(-4,(-1,-1,0,1,0,0)),(1,(-1,0,-1,-1,0,1)),(-1,(-1,0,-1,0,0,0)),(6,(-1,0,-1,0,0,1)),(-2,(-1,0,-1,1,0,0)),(24,(-1,0,0,-1,0,1)),(-24,(-1,0,0,0,0,0)),(72,(-1,0,0,0,0,1)),(-30,(-1,0,0,1,0,0)),(1,(-1,0,1,-1,0,1)),(-1,(-1,0,1,0,0,0)),(6,(-1,0,1,0,0,1)),(-2,(-1,0,1,1,0,0)),(1,(0,-1,-1,-1,0,1)),(1,(0,-1,-1,0,-1,0))]
def typedRow678 : LPoly := [(-1,(0,-1,-1,0,0,0)),(23,(0,-1,-1,0,0,1)),(1,(0,-1,-1,1,-1,0)),(-5,(0,-1,-1,1,0,0)),(1,(0,-1,-1,1,0,1)),(4,(0,-1,0,-1,0,1)),(7,(0,-1,0,0,-1,0)),(-4,(0,-1,0,0,0,0)),(41,(0,-1,0,0,0,1)),(4,(0,-1,0,1,-1,0)),(-8,(0,-1,0,1,0,0)),(4,(0,-1,0,1,0,1)),(9,(0,0,-1,-1,0,1)),(-1,(0,0,-1,0,-1,0)),(-9,(0,0,-1,0,0,0)),(153,(0,0,-1,0,0,1)),(-1,(0,0,-1,1,-1,0)),(-37,(0,0,-1,1,0,0)),(9,(0,0,-1,1,0,1)),(79,(0,0,0,-1,0,1))]
def typedRow679 : LPoly := [(-18,(0,0,0,0,-1,0)),(-79,(0,0,0,0,0,0)),(995,(0,0,0,0,0,1)),(-18,(0,0,0,1,-1,0)),(-240,(0,0,0,1,0,0)),(79,(0,0,0,1,0,1)),(9,(0,0,1,-1,0,1)),(-1,(0,0,1,0,-1,0)),(-9,(0,0,1,0,0,0)),(153,(0,0,1,0,0,1)),(-1,(0,0,1,1,-1,0)),(-37,(0,0,1,1,0,0)),(9,(0,0,1,1,0,1)),(4,(0,1,0,-1,0,1)),(-4,(0,1,0,0,0,0)),(41,(0,1,0,0,0,1)),(-8,(0,1,0,1,0,0)),(4,(0,1,0,1,0,1)),(1,(0,1,1,-1,0,1)),(-1,(0,1,1,0,0,0))]
def typedRow680 : LPoly := [(23,(0,1,1,0,0,1)),(-5,(0,1,1,1,0,0)),(1,(0,1,1,1,0,1)),(1,(1,-1,-1,0,-1,0)),(-4,(1,-1,-1,1,-1,0)),(4,(1,-1,0,0,-1,0)),(-13,(1,-1,0,1,-1,0)),(3,(1,0,-1,0,-1,0)),(6,(1,0,-1,0,0,1)),(-10,(1,0,-1,1,-1,0)),(-2,(1,0,-1,1,0,0)),(1,(1,0,-1,1,0,1)),(21,(1,0,0,0,-1,0)),(72,(1,0,0,0,0,1)),(-78,(1,0,0,1,-1,0)),(-30,(1,0,0,1,0,0)),(24,(1,0,0,1,0,1)),(3,(1,0,1,0,-1,0)),(6,(1,0,1,0,0,1)),(-10,(1,0,1,1,-1,0))]
def typedRow681 : LPoly := [(-2,(1,0,1,1,0,0)),(1,(1,0,1,1,0,1)),(10,(1,1,0,0,0,1)),(-4,(1,1,0,1,0,0)),(3,(1,1,0,1,0,1)),(4,(1,1,1,0,0,1)),(-1,(1,1,1,1,0,0))]
def typedRow682 : LPoly := ((typedRow677++typedRow678)++(typedRow679++(typedRow680++typedRow681)))
def typedRow683 : LPoly := [(1,(-1,-1,-1,-1,0,1)),(-1,(-1,-1,-1,0,0,0)),(2,(-1,-1,-1,0,0,1)),(-1,(-1,-1,-1,1,0,0)),(1,(-1,-1,0,-1,0,1)),(-1,(-1,-1,0,0,0,0)),(2,(-1,-1,0,0,0,1)),(-1,(-1,-1,0,1,0,0)),(1,(-1,0,-1,-1,0,1)),(-1,(-1,0,-1,0,0,0)),(2,(-1,0,-1,0,0,1)),(-1,(-1,0,-1,1,0,0)),(6,(-1,0,0,-1,0,1)),(-6,(-1,0,0,0,0,0)),(12,(-1,0,0,0,0,1)),(-6,(-1,0,0,1,0,0)),(1,(-1,0,1,-1,0,1)),(-1,(-1,0,1,0,0,0)),(2,(-1,0,1,0,0,1)),(-1,(-1,0,1,1,0,0))]
def typedRow684 : LPoly := [(1,(0,-1,-1,-1,0,1)),(2,(0,-1,-1,0,-1,0)),(-1,(0,-1,-1,0,0,0)),(6,(0,-1,-1,0,0,1)),(1,(0,-1,-1,1,-1,0)),(-1,(0,-1,-1,1,0,0)),(1,(0,-1,-1,1,0,1)),(1,(0,-1,0,-1,0,1)),(2,(0,-1,0,0,-1,0)),(-1,(0,-1,0,0,0,0)),(6,(0,-1,0,0,0,1)),(1,(0,-1,0,1,-1,0)),(-1,(0,-1,0,1,0,0)),(1,(0,-1,0,1,0,1)),(3,(0,0,-1,-1,0,1)),(-1,(0,0,-1,0,-1,0)),(-3,(0,0,-1,0,0,0)),(29,(0,0,-1,0,0,1)),(-1,(0,0,-1,1,-1,0)),(-7,(0,0,-1,1,0,0))]
def typedRow685 : LPoly := [(3,(0,0,-1,1,0,1)),(10,(0,0,0,-1,0,1)),(-5,(0,0,0,0,-1,0)),(-10,(0,0,0,0,0,0)),(97,(0,0,0,0,0,1)),(-5,(0,0,0,1,-1,0)),(-22,(0,0,0,1,0,0)),(10,(0,0,0,1,0,1)),(3,(0,0,1,-1,0,1)),(-1,(0,0,1,0,-1,0)),(-3,(0,0,1,0,0,0)),(29,(0,0,1,0,0,1)),(-1,(0,0,1,1,-1,0)),(-7,(0,0,1,1,0,0)),(3,(0,0,1,1,0,1)),(1,(0,1,0,-1,0,1)),(-1,(0,1,0,0,0,0)),(6,(0,1,0,0,0,1)),(-1,(0,1,0,1,0,0)),(1,(0,1,0,1,0,1))]
def typedRow686 : LPoly := [(1,(0,1,1,-1,0,1)),(-1,(0,1,1,0,0,0)),(6,(0,1,1,0,0,1)),(-1,(0,1,1,1,0,0)),(1,(0,1,1,1,0,1)),(1,(1,-1,-1,0,-1,0)),(-3,(1,-1,-1,1,-1,0)),(1,(1,-1,0,0,-1,0)),(-3,(1,-1,0,1,-1,0)),(1,(1,0,-1,0,-1,0)),(2,(1,0,-1,0,0,1)),(-4,(1,0,-1,1,-1,0)),(-1,(1,0,-1,1,0,0)),(1,(1,0,-1,1,0,1)),(2,(1,0,0,0,-1,0)),(12,(1,0,0,0,0,1)),(-11,(1,0,0,1,-1,0)),(-6,(1,0,0,1,0,0)),(6,(1,0,0,1,0,1)),(1,(1,0,1,0,-1,0))]
def typedRow687 : LPoly := [(2,(1,0,1,0,0,1)),(-4,(1,0,1,1,-1,0)),(-1,(1,0,1,1,0,0)),(1,(1,0,1,1,0,1)),(2,(1,1,0,0,0,1)),(-1,(1,1,0,1,0,0)),(1,(1,1,0,1,0,1)),(2,(1,1,1,0,0,1)),(-1,(1,1,1,1,0,0)),(1,(1,1,1,1,0,1))]
def typedRow688 : LPoly := ((typedRow683++typedRow684)++(typedRow685++(typedRow686++typedRow687)))
def SixDet16S1_0_1_2_3_4_6_7_8_9_10Val : UPoly := [(1,typedRow660),(2,typedRow661),(3,typedRow662),(4,typedRow663),(5,typedRow664),(6,typedRow667),(7,typedRow671),(8,typedRow676),(9,typedRow682),(10,typedRow688)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S1_0_1_2_3_4_6_7_8_9_10 : detFuel 10 SixDet16M [0, 1, 2, 3, 4, 6, 7, 8, 9, 10] 1 = SixDet16S1_0_1_2_3_4_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 9 SixDet16M [1, 2, 3, 4, 6, 7, 8, 9, 10] 2)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 9 SixDet16M [0, 2, 3, 4, 6, 7, 8, 9, 10] 2))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 9 SixDet16M [0, 1, 3, 4, 6, 7, 8, 9, 10] 2)) (addUP (mulEntry (Entry.off (0, 0, 0, -1, 0, 0)) (detFuel 9 SixDet16M [0, 1, 2, 3, 6, 7, 8, 9, 10] 2)) ([])))) = SixDet16S1_0_1_2_3_4_6_7_8_9_10Val
  rw [SixDet16S2_1_2_3_4_6_7_8_9_10, SixDet16S2_0_2_3_4_6_7_8_9_10, SixDet16S2_0_1_3_4_6_7_8_9_10, SixDet16S2_0_1_2_3_6_7_8_9_10]
  all_goals decide +kernel

def typedRow689 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow690 : LPoly := [(-1,(0,0,0,-1,0,1)),(23,(0,0,0,0,0,0))]
def typedRow691 : LPoly := [(-19,(0,0,0,-1,0,1)),(219,(0,0,0,0,0,0))]
def typedRow692 : LPoly := [(-1,(-1,0,0,-1,1,1)),(1,(-1,0,0,0,0,0)),(1,(-1,0,0,0,1,0)),(1,(0,-1,0,0,0,0)),(1,(0,0,-1,0,0,0)),(-144,(0,0,0,-1,0,1)),(1123,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,0)),(1,(1,0,0,0,-1,0)),(1,(1,0,0,0,0,0))]
def typedRow693 : LPoly := [(-1,(-1,0,0,-1,0,1)),(-13,(-1,0,0,-1,1,1)),(13,(-1,0,0,0,0,0)),(13,(-1,0,0,0,1,0)),(1,(-1,0,0,0,1,1)),(-1,(0,-1,0,-1,0,1)),(12,(0,-1,0,0,0,0)),(-1,(0,0,-1,-1,0,1)),(15,(0,0,-1,0,0,0)),(-560,(0,0,0,-1,0,1)),(3378,(0,0,0,0,0,0)),(-14,(0,0,0,0,0,1)),(-1,(0,0,1,-1,0,1)),(15,(0,0,1,0,0,0)),(-1,(0,1,0,-1,0,1)),(12,(0,1,0,0,0,0)),(-1,(1,0,0,-1,0,1)),(13,(1,0,0,0,-1,0)),(13,(1,0,0,0,0,0))]
def typedRow694 : LPoly := [(1,(-1,-1,0,0,0,0)),(-10,(-1,0,0,-1,0,1)),(-64,(-1,0,0,-1,1,1)),(63,(-1,0,0,0,0,0)),(64,(-1,0,0,0,1,0)),(10,(-1,0,0,0,1,1)),(-1,(-1,1,0,-1,1,1)),(1,(-1,1,0,0,1,0)),(1,(0,-1,-1,0,0,0)),(-8,(0,-1,0,-1,0,1)),(54,(0,-1,0,0,0,0)),(-11,(0,0,-1,-1,0,1)),(84,(0,0,-1,0,0,0)),(-1198,(0,0,0,-1,0,1)),(-1,(0,0,0,-1,1,1)),(1,(0,0,0,0,-1,0)),(6087,(0,0,0,0,0,0)),(-72,(0,0,0,0,0,1)),(1,(0,0,0,0,1,0)),(-1,(0,0,0,0,1,1))]
def typedRow695 : LPoly := [(-11,(0,0,1,-1,0,1)),(84,(0,0,1,0,0,0)),(-8,(0,1,0,-1,0,1)),(54,(0,1,0,0,0,0)),(1,(0,1,1,0,0,0)),(1,(1,-1,0,0,-1,0)),(-10,(1,0,0,-1,0,1)),(64,(1,0,0,0,-1,0)),(63,(1,0,0,0,0,0)),(-1,(1,0,0,0,0,1)),(1,(1,1,0,0,0,0))]
def typedRow696 : LPoly := (typedRow694++typedRow695)
def typedRow697 : LPoly := [(-1,(-1,-1,0,-1,0,1)),(7,(-1,-1,0,0,0,0)),(-1,(-1,0,-1,-1,1,1)),(1,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,1,0)),(-34,(-1,0,0,-1,0,1)),(-149,(-1,0,0,-1,1,1)),(143,(-1,0,0,0,0,0)),(149,(-1,0,0,0,1,0)),(34,(-1,0,0,0,1,1)),(-1,(-1,0,1,-1,1,1)),(1,(-1,0,1,0,0,0)),(1,(-1,0,1,0,1,0)),(-7,(-1,1,0,-1,1,1)),(7,(-1,1,0,0,1,0)),(1,(-1,1,0,0,1,1)),(-1,(0,-1,-1,-1,0,1)),(9,(0,-1,-1,0,0,0)),(-21,(0,-1,0,-1,0,1)),(-1,(0,-1,0,0,-1,0))]
def typedRow698 : LPoly := [(114,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,0,1)),(-41,(0,0,-1,-1,0,1)),(220,(0,0,-1,0,0,0)),(-1,(0,0,-1,0,0,1)),(-1407,(0,0,0,-1,0,1)),(-8,(0,0,0,-1,1,1)),(8,(0,0,0,0,-1,0)),(6441,(0,0,0,0,0,0)),(-169,(0,0,0,0,0,1)),(8,(0,0,0,0,1,0)),(-8,(0,0,0,0,1,1)),(-41,(0,0,1,-1,0,1)),(220,(0,0,1,0,0,0)),(-1,(0,0,1,0,0,1)),(-21,(0,1,0,-1,0,1)),(1,(0,1,0,-1,1,1)),(114,(0,1,0,0,0,0)),(-1,(0,1,0,0,0,1)),(-1,(0,1,0,0,1,0))]
def typedRow699 : LPoly := [(1,(0,1,0,0,1,1)),(-1,(0,1,1,-1,0,1)),(9,(0,1,1,0,0,0)),(7,(1,-1,0,0,-1,0)),(1,(1,0,-1,0,-1,0)),(1,(1,0,-1,0,0,0)),(-34,(1,0,0,-1,0,1)),(149,(1,0,0,0,-1,0)),(143,(1,0,0,0,0,0)),(-9,(1,0,0,0,0,1)),(1,(1,0,1,0,-1,0)),(1,(1,0,1,0,0,0)),(-1,(1,1,0,-1,0,1)),(7,(1,1,0,0,0,0))]
def typedRow700 : LPoly := (typedRow697++(typedRow698++typedRow699))
def typedRow701 : LPoly := [(1,(-1,-1,-1,0,0,0)),(-4,(-1,-1,0,-1,0,1)),(16,(-1,-1,0,0,0,0)),(-1,(-1,0,-1,-1,0,1)),(-6,(-1,0,-1,-1,1,1)),(5,(-1,0,-1,0,0,0)),(6,(-1,0,-1,0,1,0)),(1,(-1,0,-1,0,1,1)),(-49,(-1,0,0,-1,0,1)),(-166,(-1,0,0,-1,1,1)),(157,(-1,0,0,0,0,0)),(166,(-1,0,0,0,1,0)),(46,(-1,0,0,0,1,1)),(-1,(-1,0,1,-1,0,1)),(-6,(-1,0,1,-1,1,1)),(5,(-1,0,1,0,0,0)),(6,(-1,0,1,0,1,0)),(1,(-1,0,1,0,1,1)),(-16,(-1,1,0,-1,1,1)),(16,(-1,1,0,0,1,0))]
def typedRow702 : LPoly := [(4,(-1,1,0,0,1,1)),(-1,(-1,1,1,-1,1,1)),(1,(-1,1,1,0,1,0)),(-5,(0,-1,-1,-1,0,1)),(26,(0,-1,-1,0,0,0)),(-21,(0,-1,0,-1,0,1)),(-4,(0,-1,0,0,-1,0)),(116,(0,-1,0,0,0,0)),(-4,(0,-1,0,0,0,1)),(-62,(0,0,-1,-1,0,1)),(276,(0,0,-1,0,0,0)),(-6,(0,0,-1,0,0,1)),(-859,(0,0,0,-1,0,1)),(-20,(0,0,0,-1,1,1)),(20,(0,0,0,0,-1,0)),(3763,(0,0,0,0,0,0)),(-182,(0,0,0,0,0,1)),(20,(0,0,0,0,1,0)),(-20,(0,0,0,0,1,1)),(-62,(0,0,1,-1,0,1))]
def typedRow703 : LPoly := [(276,(0,0,1,0,0,0)),(-6,(0,0,1,0,0,1)),(-21,(0,1,0,-1,0,1)),(4,(0,1,0,-1,1,1)),(116,(0,1,0,0,0,0)),(-4,(0,1,0,0,0,1)),(-4,(0,1,0,0,1,0)),(5,(0,1,0,0,1,1)),(-5,(0,1,1,-1,0,1)),(26,(0,1,1,0,0,0)),(1,(1,-1,-1,0,-1,0)),(16,(1,-1,0,0,-1,0)),(-1,(1,0,-1,-1,0,1)),(6,(1,0,-1,0,-1,0)),(5,(1,0,-1,0,0,0)),(-49,(1,0,0,-1,0,1)),(166,(1,0,0,0,-1,0)),(157,(1,0,0,0,0,0)),(-25,(1,0,0,0,0,1)),(-1,(1,0,1,-1,0,1))]
def typedRow704 : LPoly := [(6,(1,0,1,0,-1,0)),(5,(1,0,1,0,0,0)),(-4,(1,1,0,-1,0,1)),(16,(1,1,0,0,0,0)),(-1,(1,1,0,0,0,1)),(1,(1,1,1,0,0,0))]
def typedRow705 : LPoly := ((typedRow701++typedRow702)++(typedRow703++typedRow704))
def typedRow706 : LPoly := [(-1,(-1,-1,-1,-1,0,1)),(4,(-1,-1,-1,0,0,0)),(-4,(-1,-1,0,-1,0,1)),(13,(-1,-1,0,0,0,0)),(-2,(-1,0,-1,-1,0,1)),(-10,(-1,0,-1,-1,1,1)),(6,(-1,0,-1,0,0,0)),(10,(-1,0,-1,0,1,0)),(3,(-1,0,-1,0,1,1)),(-30,(-1,0,0,-1,0,1)),(-78,(-1,0,0,-1,1,1)),(78,(-1,0,0,0,0,0)),(78,(-1,0,0,0,1,0)),(21,(-1,0,0,0,1,1)),(-2,(-1,0,1,-1,0,1)),(-10,(-1,0,1,-1,1,1)),(6,(-1,0,1,0,0,0)),(10,(-1,0,1,0,1,0)),(3,(-1,0,1,0,1,1)),(-13,(-1,1,0,-1,1,1))]
def typedRow707 : LPoly := [(13,(-1,1,0,0,1,0)),(4,(-1,1,0,0,1,1)),(-4,(-1,1,1,-1,1,1)),(4,(-1,1,1,0,1,0)),(1,(-1,1,1,0,1,1)),(-5,(0,-1,-1,-1,0,1)),(-1,(0,-1,-1,0,-1,0)),(27,(0,-1,-1,0,0,0)),(-1,(0,-1,-1,0,0,1)),(-8,(0,-1,0,-1,0,1)),(-4,(0,-1,0,0,-1,0)),(54,(0,-1,0,0,0,0)),(-4,(0,-1,0,0,0,1)),(-37,(0,0,-1,-1,0,1)),(-1,(0,0,-1,-1,1,1)),(1,(0,0,-1,0,-1,0)),(154,(0,0,-1,0,0,0)),(-9,(0,0,-1,0,0,1)),(1,(0,0,-1,0,1,0)),(-1,(0,0,-1,0,1,1))]
def typedRow708 : LPoly := [(-240,(0,0,0,-1,0,1)),(-18,(0,0,0,-1,1,1)),(18,(0,0,0,0,-1,0)),(1064,(0,0,0,0,0,0)),(-79,(0,0,0,0,0,1)),(18,(0,0,0,0,1,0)),(-18,(0,0,0,0,1,1)),(-37,(0,0,1,-1,0,1)),(-1,(0,0,1,-1,1,1)),(1,(0,0,1,0,-1,0)),(154,(0,0,1,0,0,0)),(-9,(0,0,1,0,0,1)),(1,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(-8,(0,1,0,-1,0,1)),(4,(0,1,0,-1,1,1)),(54,(0,1,0,0,0,0)),(-4,(0,1,0,0,0,1)),(-4,(0,1,0,0,1,0)),(7,(0,1,0,0,1,1))]
def typedRow709 : LPoly := [(-5,(0,1,1,-1,0,1)),(1,(0,1,1,-1,1,1)),(27,(0,1,1,0,0,0)),(-1,(0,1,1,0,0,1)),(-1,(0,1,1,0,1,0)),(1,(0,1,1,0,1,1)),(4,(1,-1,-1,0,-1,0)),(13,(1,-1,0,0,-1,0)),(-2,(1,0,-1,-1,0,1)),(10,(1,0,-1,0,-1,0)),(6,(1,0,-1,0,0,0)),(-1,(1,0,-1,0,0,1)),(-30,(1,0,0,-1,0,1)),(78,(1,0,0,0,-1,0)),(78,(1,0,0,0,0,0)),(-24,(1,0,0,0,0,1)),(-2,(1,0,1,-1,0,1)),(10,(1,0,1,0,-1,0)),(6,(1,0,1,0,0,0)),(-1,(1,0,1,0,0,1))]
def typedRow710 : LPoly := [(-4,(1,1,0,-1,0,1)),(13,(1,1,0,0,0,0)),(-3,(1,1,0,0,0,1)),(-1,(1,1,1,-1,0,1)),(4,(1,1,1,0,0,0))]
def typedRow711 : LPoly := ((typedRow706++typedRow707)++(typedRow708++(typedRow709++typedRow710)))
def typedRow712 : LPoly := [(-1,(-1,-1,-1,-1,0,1)),(3,(-1,-1,-1,0,0,0)),(-1,(-1,-1,0,-1,0,1)),(3,(-1,-1,0,0,0,0)),(-1,(-1,0,-1,-1,0,1)),(-4,(-1,0,-1,-1,1,1)),(2,(-1,0,-1,0,0,0)),(4,(-1,0,-1,0,1,0)),(1,(-1,0,-1,0,1,1)),(-6,(-1,0,0,-1,0,1)),(-11,(-1,0,0,-1,1,1)),(13,(-1,0,0,0,0,0)),(11,(-1,0,0,0,1,0)),(2,(-1,0,0,0,1,1)),(-1,(-1,0,1,-1,0,1)),(-4,(-1,0,1,-1,1,1)),(2,(-1,0,1,0,0,0)),(4,(-1,0,1,0,1,0)),(1,(-1,0,1,0,1,1)),(-3,(-1,1,0,-1,1,1))]
def typedRow713 : LPoly := [(3,(-1,1,0,0,1,0)),(1,(-1,1,0,0,1,1)),(-3,(-1,1,1,-1,1,1)),(3,(-1,1,1,0,1,0)),(1,(-1,1,1,0,1,1)),(-1,(0,-1,-1,-1,0,1)),(-1,(0,-1,-1,0,-1,0)),(9,(0,-1,-1,0,0,0)),(-1,(0,-1,-1,0,0,1)),(-1,(0,-1,0,-1,0,1)),(-1,(0,-1,0,0,-1,0)),(9,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,0,1)),(-7,(0,0,-1,-1,0,1)),(-1,(0,0,-1,-1,1,1)),(1,(0,0,-1,0,-1,0)),(30,(0,0,-1,0,0,0)),(-3,(0,0,-1,0,0,1)),(1,(0,0,-1,0,1,0)),(-1,(0,0,-1,0,1,1))]
def typedRow714 : LPoly := [(-22,(0,0,0,-1,0,1)),(-5,(0,0,0,-1,1,1)),(5,(0,0,0,0,-1,0)),(104,(0,0,0,0,0,0)),(-10,(0,0,0,0,0,1)),(5,(0,0,0,0,1,0)),(-5,(0,0,0,0,1,1)),(-7,(0,0,1,-1,0,1)),(-1,(0,0,1,-1,1,1)),(1,(0,0,1,0,-1,0)),(30,(0,0,1,0,0,0)),(-3,(0,0,1,0,0,1)),(1,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(-1,(0,1,0,-1,0,1)),(1,(0,1,0,-1,1,1)),(9,(0,1,0,0,0,0)),(-1,(0,1,0,0,0,1)),(-1,(0,1,0,0,1,0)),(2,(0,1,0,0,1,1))]
def typedRow715 : LPoly := [(-1,(0,1,1,-1,0,1)),(1,(0,1,1,-1,1,1)),(9,(0,1,1,0,0,0)),(-1,(0,1,1,0,0,1)),(-1,(0,1,1,0,1,0)),(2,(0,1,1,0,1,1)),(3,(1,-1,-1,0,-1,0)),(3,(1,-1,0,0,-1,0)),(-1,(1,0,-1,-1,0,1)),(4,(1,0,-1,0,-1,0)),(2,(1,0,-1,0,0,0)),(-1,(1,0,-1,0,0,1)),(-6,(1,0,0,-1,0,1)),(11,(1,0,0,0,-1,0)),(13,(1,0,0,0,0,0)),(-6,(1,0,0,0,0,1)),(-1,(1,0,1,-1,0,1)),(4,(1,0,1,0,-1,0)),(2,(1,0,1,0,0,0)),(-1,(1,0,1,0,0,1))]
def typedRow716 : LPoly := [(-1,(1,1,0,-1,0,1)),(3,(1,1,0,0,0,0)),(-1,(1,1,0,0,0,1)),(-1,(1,1,1,-1,0,1)),(3,(1,1,1,0,0,0)),(-1,(1,1,1,0,0,1))]
def typedRow717 : LPoly := ((typedRow712++typedRow713)++(typedRow714++(typedRow715++typedRow716)))
def SixDet16S1_0_2_3_4_5_6_7_8_9_10Val : UPoly := [(1,typedRow689),(2,typedRow690),(3,typedRow691),(4,typedRow692),(5,typedRow693),(6,typedRow696),(7,typedRow700),(8,typedRow705),(9,typedRow711),(10,typedRow717)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S1_0_2_3_4_5_6_7_8_9_10 : detFuel 10 SixDet16M [0, 2, 3, 4, 5, 6, 7, 8, 9, 10] 1 = SixDet16S1_0_2_3_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 9 SixDet16M [2, 3, 4, 5, 6, 7, 8, 9, 10] 2)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 9 SixDet16M [0, 3, 4, 5, 6, 7, 8, 9, 10] 2))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, -1, 0, 0)) (detFuel 9 SixDet16M [0, 2, 3, 5, 6, 7, 8, 9, 10] 2))) (addUP (mulEntry (Entry.off (0, 0, 0, -1, 0, 0)) (detFuel 9 SixDet16M [0, 2, 3, 4, 6, 7, 8, 9, 10] 2)) ([])))) = SixDet16S1_0_2_3_4_5_6_7_8_9_10Val
  rw [SixDet16S2_2_3_4_5_6_7_8_9_10, SixDet16S2_0_3_4_5_6_7_8_9_10, SixDet16S2_0_2_3_5_6_7_8_9_10, SixDet16S2_0_2_3_4_6_7_8_9_10]
  all_goals decide +kernel

def typedRow718 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow719 : LPoly := [(26,(0,0,0,0,0,0))]
def typedRow720 : LPoly := [(285,(0,0,0,0,0,0))]
def typedRow721 : LPoly := [(1,(-1,0,0,0,0,0)),(1,(-1,0,0,0,1,0)),(1,(0,-1,0,0,0,0)),(1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,0)),(1721,(0,0,0,0,0,0)),(1,(0,0,0,1,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,0)),(1,(1,0,0,0,-1,0)),(1,(1,0,0,0,0,0))]
def typedRow722 : LPoly := [(16,(-1,0,0,0,0,0)),(15,(-1,0,0,0,1,0)),(15,(0,-1,0,0,0,0)),(18,(0,0,-1,0,0,0)),(16,(0,0,0,-1,0,0)),(6277,(0,0,0,0,0,0)),(16,(0,0,0,1,0,0)),(18,(0,0,1,0,0,0)),(15,(0,1,0,0,0,0)),(15,(1,0,0,0,-1,0)),(16,(1,0,0,0,0,0))]
def typedRow723 : LPoly := [(1,(-1,-1,0,0,0,0)),(1,(-1,0,0,-1,0,0)),(100,(-1,0,0,0,0,0)),(89,(-1,0,0,0,1,0)),(1,(-1,0,0,1,1,0)),(1,(-1,1,0,0,1,0)),(1,(0,-1,-1,0,0,0)),(87,(0,-1,0,0,0,0)),(126,(0,0,-1,0,0,0)),(99,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,0)),(14261,(0,0,0,0,0,0)),(1,(0,0,0,0,1,0)),(99,(0,0,0,1,0,0)),(126,(0,0,1,0,0,0)),(87,(0,1,0,0,0,0)),(1,(0,1,1,0,0,0)),(1,(1,-1,0,0,-1,0)),(1,(1,0,0,-1,-1,0)),(89,(1,0,0,0,-1,0))]
def typedRow724 : LPoly := [(100,(1,0,0,0,0,0)),(1,(1,0,0,1,0,0)),(1,(1,1,0,0,0,0))]
def typedRow725 : LPoly := (typedRow723++typedRow724)
def typedRow726 : LPoly := [(10,(-1,-1,0,0,0,0)),(1,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,1,0)),(11,(-1,0,0,-1,0,0)),(310,(-1,0,0,0,0,0)),(266,(-1,0,0,0,1,0)),(10,(-1,0,0,1,1,0)),(1,(-1,0,1,0,0,0)),(1,(-1,0,1,0,1,0)),(9,(-1,1,0,0,1,0)),(12,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,0,0)),(-1,(0,-1,0,0,-1,0)),(249,(0,-1,0,0,0,0)),(1,(0,-1,0,1,0,0)),(1,(0,0,-1,-1,0,0)),(437,(0,0,-1,0,0,0)),(1,(0,0,-1,1,0,0)),(-1,(0,0,0,-1,-1,0)),(302,(0,0,0,-1,0,0))]
def typedRow727 : LPoly := [(10,(0,0,0,0,-1,0)),(20090,(0,0,0,0,0,0)),(10,(0,0,0,0,1,0)),(302,(0,0,0,1,0,0)),(-1,(0,0,0,1,1,0)),(1,(0,0,1,-1,0,0)),(437,(0,0,1,0,0,0)),(1,(0,0,1,1,0,0)),(1,(0,1,0,-1,0,0)),(249,(0,1,0,0,0,0)),(-1,(0,1,0,0,1,0)),(1,(0,1,0,1,0,0)),(12,(0,1,1,0,0,0)),(9,(1,-1,0,0,-1,0)),(1,(1,0,-1,0,-1,0)),(1,(1,0,-1,0,0,0)),(10,(1,0,0,-1,-1,0)),(266,(1,0,0,0,-1,0)),(310,(1,0,0,0,0,0)),(11,(1,0,0,1,0,0))]
def typedRow728 : LPoly := [(1,(1,0,1,0,-1,0)),(1,(1,0,1,0,0,0)),(10,(1,1,0,0,0,0))]
def typedRow729 : LPoly := (typedRow726++(typedRow727++typedRow728))
def typedRow730 : LPoly := [(1,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,-1,0,0)),(35,(-1,-1,0,0,0,0)),(8,(-1,0,-1,0,0,0)),(8,(-1,0,-1,0,1,0)),(42,(-1,0,0,-1,0,0)),(501,(-1,0,0,0,0,0)),(421,(-1,0,0,0,1,0)),(34,(-1,0,0,1,1,0)),(8,(-1,0,1,0,0,0)),(8,(-1,0,1,0,1,0)),(29,(-1,1,0,0,1,0)),(1,(-1,1,0,1,1,0)),(1,(-1,1,1,0,1,0)),(50,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,-1,0)),(6,(0,-1,0,-1,0,0)),(-6,(0,-1,0,0,-1,0)),(371,(0,-1,0,0,0,0)),(6,(0,-1,0,1,0,0))]
def typedRow731 : LPoly := [(8,(0,0,-1,-1,0,0)),(791,(0,0,-1,0,0,0)),(8,(0,0,-1,1,0,0)),(-7,(0,0,0,-1,-1,0)),(478,(0,0,0,-1,0,0)),(35,(0,0,0,0,-1,0)),(16944,(0,0,0,0,0,0)),(35,(0,0,0,0,1,0)),(478,(0,0,0,1,0,0)),(-7,(0,0,0,1,1,0)),(8,(0,0,1,-1,0,0)),(791,(0,0,1,0,0,0)),(8,(0,0,1,1,0,0)),(6,(0,1,0,-1,0,0)),(371,(0,1,0,0,0,0)),(-6,(0,1,0,0,1,0)),(6,(0,1,0,1,0,0)),(1,(0,1,0,1,1,0)),(50,(0,1,1,0,0,0)),(1,(1,-1,-1,0,-1,0))]
def typedRow732 : LPoly := [(1,(1,-1,0,-1,-1,0)),(29,(1,-1,0,0,-1,0)),(8,(1,0,-1,0,-1,0)),(8,(1,0,-1,0,0,0)),(34,(1,0,0,-1,-1,0)),(421,(1,0,0,0,-1,0)),(501,(1,0,0,0,0,0)),(42,(1,0,0,1,0,0)),(8,(1,0,1,0,-1,0)),(8,(1,0,1,0,0,0)),(35,(1,1,0,0,0,0)),(1,(1,1,0,1,0,0)),(1,(1,1,1,0,0,0))]
def typedRow733 : LPoly := (typedRow730++(typedRow731++typedRow732))
def typedRow734 : LPoly := [(7,(-1,-1,-1,0,0,0)),(5,(-1,-1,0,-1,0,0)),(51,(-1,-1,0,0,0,0)),(1,(-1,0,-1,-1,0,0)),(19,(-1,0,-1,0,0,0)),(21,(-1,0,-1,0,1,0)),(1,(-1,0,-1,1,1,0)),(67,(-1,0,0,-1,0,0)),(408,(-1,0,0,0,0,0)),(338,(-1,0,0,0,1,0)),(46,(-1,0,0,1,1,0)),(1,(-1,0,1,-1,0,0)),(19,(-1,0,1,0,0,0)),(21,(-1,0,1,0,1,0)),(1,(-1,0,1,1,1,0)),(40,(-1,1,0,0,1,0)),(4,(-1,1,0,1,1,0)),(6,(-1,1,1,0,1,0)),(1,(0,-1,-1,-1,0,0)),(-1,(0,-1,-1,0,-1,0))]
def typedRow735 : LPoly := [(87,(0,-1,-1,0,0,0)),(1,(0,-1,-1,1,0,0)),(4,(0,-1,0,-1,-1,0)),(12,(0,-1,0,-1,0,0)),(-11,(0,-1,0,0,-1,0)),(280,(0,-1,0,0,0,0)),(12,(0,-1,0,1,0,0)),(20,(0,0,-1,-1,0,0)),(1,(0,0,-1,0,-1,0)),(723,(0,0,-1,0,0,0)),(1,(0,0,-1,0,1,0)),(20,(0,0,-1,1,0,0)),(-13,(0,0,0,-1,-1,0)),(377,(0,0,0,-1,0,0)),(51,(0,0,0,0,-1,0)),(7965,(0,0,0,0,0,0)),(51,(0,0,0,0,1,0)),(377,(0,0,0,1,0,0)),(-13,(0,0,0,1,1,0)),(20,(0,0,1,-1,0,0))]
def typedRow736 : LPoly := [(1,(0,0,1,0,-1,0)),(723,(0,0,1,0,0,0)),(1,(0,0,1,0,1,0)),(20,(0,0,1,1,0,0)),(12,(0,1,0,-1,0,0)),(280,(0,1,0,0,0,0)),(-11,(0,1,0,0,1,0)),(12,(0,1,0,1,0,0)),(4,(0,1,0,1,1,0)),(1,(0,1,1,-1,0,0)),(87,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0)),(1,(0,1,1,1,0,0)),(6,(1,-1,-1,0,-1,0)),(4,(1,-1,0,-1,-1,0)),(40,(1,-1,0,0,-1,0)),(1,(1,0,-1,-1,-1,0)),(21,(1,0,-1,0,-1,0)),(19,(1,0,-1,0,0,0)),(1,(1,0,-1,1,0,0))]
def typedRow737 : LPoly := [(46,(1,0,0,-1,-1,0)),(338,(1,0,0,0,-1,0)),(408,(1,0,0,0,0,0)),(67,(1,0,0,1,0,0)),(1,(1,0,1,-1,-1,0)),(21,(1,0,1,0,-1,0)),(19,(1,0,1,0,0,0)),(1,(1,0,1,1,0,0)),(51,(1,1,0,0,0,0)),(5,(1,1,0,1,0,0)),(7,(1,1,1,0,0,0))]
def typedRow738 : LPoly := ((typedRow734++typedRow735)++(typedRow736++typedRow737))
def typedRow739 : LPoly := [(1,(-1,-1,-1,-1,0,0)),(13,(-1,-1,-1,0,0,0)),(7,(-1,-1,0,-1,0,0)),(28,(-1,-1,0,0,0,0)),(3,(-1,0,-1,-1,0,0)),(14,(-1,0,-1,0,0,0)),(20,(-1,0,-1,0,1,0)),(3,(-1,0,-1,1,1,0)),(41,(-1,0,0,-1,0,0)),(152,(-1,0,0,0,0,0)),(119,(-1,0,0,0,1,0)),(21,(-1,0,0,1,1,0)),(3,(-1,0,1,-1,0,0)),(14,(-1,0,1,0,0,0)),(20,(-1,0,1,0,1,0)),(3,(-1,0,1,1,1,0)),(22,(-1,1,0,0,1,0)),(4,(-1,1,0,1,1,0)),(10,(-1,1,1,0,1,0)),(1,(-1,1,1,1,1,0))]
def typedRow740 : LPoly := [(1,(0,-1,-1,-1,-1,0)),(3,(0,-1,-1,-1,0,0)),(-3,(0,-1,-1,0,-1,0)),(60,(0,-1,-1,0,0,0)),(3,(0,-1,-1,1,0,0)),(4,(0,-1,0,-1,-1,0)),(9,(0,-1,0,-1,0,0)),(-6,(0,-1,0,0,-1,0)),(99,(0,-1,0,0,0,0)),(9,(0,-1,0,1,0,0)),(-1,(0,0,-1,-1,-1,0)),(17,(0,0,-1,-1,0,0)),(3,(0,0,-1,0,-1,0)),(300,(0,0,-1,0,0,0)),(3,(0,0,-1,0,1,0)),(17,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,1,0)),(-5,(0,0,0,-1,-1,0)),(129,(0,0,0,-1,0,0)),(28,(0,0,0,0,-1,0))]
def typedRow741 : LPoly := [(1824,(0,0,0,0,0,0)),(28,(0,0,0,0,1,0)),(129,(0,0,0,1,0,0)),(-5,(0,0,0,1,1,0)),(-1,(0,0,1,-1,-1,0)),(17,(0,0,1,-1,0,0)),(3,(0,0,1,0,-1,0)),(300,(0,0,1,0,0,0)),(3,(0,0,1,0,1,0)),(17,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(9,(0,1,0,-1,0,0)),(99,(0,1,0,0,0,0)),(-6,(0,1,0,0,1,0)),(9,(0,1,0,1,0,0)),(4,(0,1,0,1,1,0)),(3,(0,1,1,-1,0,0)),(60,(0,1,1,0,0,0)),(-3,(0,1,1,0,1,0)),(3,(0,1,1,1,0,0))]
def typedRow742 : LPoly := [(1,(0,1,1,1,1,0)),(1,(1,-1,-1,-1,-1,0)),(10,(1,-1,-1,0,-1,0)),(4,(1,-1,0,-1,-1,0)),(22,(1,-1,0,0,-1,0)),(3,(1,0,-1,-1,-1,0)),(20,(1,0,-1,0,-1,0)),(14,(1,0,-1,0,0,0)),(3,(1,0,-1,1,0,0)),(21,(1,0,0,-1,-1,0)),(119,(1,0,0,0,-1,0)),(152,(1,0,0,0,0,0)),(41,(1,0,0,1,0,0)),(3,(1,0,1,-1,-1,0)),(20,(1,0,1,0,-1,0)),(14,(1,0,1,0,0,0)),(3,(1,0,1,1,0,0)),(28,(1,1,0,0,0,0)),(7,(1,1,0,1,0,0)),(13,(1,1,1,0,0,0))]
def typedRow743 : LPoly := [(1,(1,1,1,1,0,0))]
def typedRow744 : LPoly := ((typedRow739++typedRow740)++(typedRow741++(typedRow742++typedRow743)))
def typedRow745 : LPoly := [(2,(-1,-1,-1,-1,0,0)),(5,(-1,-1,-1,0,0,0)),(2,(-1,-1,0,-1,0,0)),(5,(-1,-1,0,0,0,0)),(1,(-1,0,-1,-1,0,0)),(3,(-1,0,-1,0,0,0)),(5,(-1,0,-1,0,1,0)),(1,(-1,0,-1,1,1,0)),(7,(-1,0,0,-1,0,0)),(20,(-1,0,0,0,0,0)),(13,(-1,0,0,0,1,0)),(2,(-1,0,0,1,1,0)),(1,(-1,0,1,-1,0,0)),(3,(-1,0,1,0,0,0)),(5,(-1,0,1,0,1,0)),(1,(-1,0,1,1,1,0)),(4,(-1,1,0,0,1,0)),(1,(-1,1,0,1,1,0)),(4,(-1,1,1,0,1,0)),(1,(-1,1,1,1,1,0))]
def typedRow746 : LPoly := [(1,(0,-1,-1,-1,-1,0)),(2,(0,-1,-1,-1,0,0)),(-1,(0,-1,-1,0,-1,0)),(13,(0,-1,-1,0,0,0)),(2,(0,-1,-1,1,0,0)),(1,(0,-1,0,-1,-1,0)),(2,(0,-1,0,-1,0,0)),(-1,(0,-1,0,0,-1,0)),(13,(0,-1,0,0,0,0)),(2,(0,-1,0,1,0,0)),(4,(0,0,-1,-1,0,0)),(1,(0,0,-1,0,-1,0)),(44,(0,0,-1,0,0,0)),(1,(0,0,-1,0,1,0)),(4,(0,0,-1,1,0,0)),(13,(0,0,0,-1,0,0)),(5,(0,0,0,0,-1,0)),(147,(0,0,0,0,0,0)),(5,(0,0,0,0,1,0)),(13,(0,0,0,1,0,0))]
def typedRow747 : LPoly := [(4,(0,0,1,-1,0,0)),(1,(0,0,1,0,-1,0)),(44,(0,0,1,0,0,0)),(1,(0,0,1,0,1,0)),(4,(0,0,1,1,0,0)),(2,(0,1,0,-1,0,0)),(13,(0,1,0,0,0,0)),(-1,(0,1,0,0,1,0)),(2,(0,1,0,1,0,0)),(1,(0,1,0,1,1,0)),(2,(0,1,1,-1,0,0)),(13,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0)),(2,(0,1,1,1,0,0)),(1,(0,1,1,1,1,0)),(1,(1,-1,-1,-1,-1,0)),(4,(1,-1,-1,0,-1,0)),(1,(1,-1,0,-1,-1,0)),(4,(1,-1,0,0,-1,0)),(1,(1,0,-1,-1,-1,0))]
def typedRow748 : LPoly := [(5,(1,0,-1,0,-1,0)),(3,(1,0,-1,0,0,0)),(1,(1,0,-1,1,0,0)),(2,(1,0,0,-1,-1,0)),(13,(1,0,0,0,-1,0)),(20,(1,0,0,0,0,0)),(7,(1,0,0,1,0,0)),(1,(1,0,1,-1,-1,0)),(5,(1,0,1,0,-1,0)),(3,(1,0,1,0,0,0)),(1,(1,0,1,1,0,0)),(5,(1,1,0,0,0,0)),(2,(1,1,0,1,0,0)),(5,(1,1,1,0,0,0)),(2,(1,1,1,1,0,0))]
def typedRow749 : LPoly := ((typedRow745++typedRow746)++(typedRow747++typedRow748))
def SixDet16S1_1_2_3_4_5_6_7_8_9_10Val : UPoly := [(0,typedRow718),(1,typedRow719),(2,typedRow720),(3,typedRow721),(4,typedRow722),(5,typedRow725),(6,typedRow729),(7,typedRow733),(8,typedRow738),(9,typedRow744),(10,typedRow749)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S1_1_2_3_4_5_6_7_8_9_10 : detFuel 10 SixDet16M [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] 1 = SixDet16S1_1_2_3_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.diag 3) (detFuel 9 SixDet16M [2, 3, 4, 5, 6, 7, 8, 9, 10] 2)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 9 SixDet16M [1, 3, 4, 5, 6, 7, 8, 9, 10] 2))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, -1, 0, 0)) (detFuel 9 SixDet16M [1, 2, 3, 5, 6, 7, 8, 9, 10] 2))) (addUP (mulEntry (Entry.off (0, 0, 0, -1, 0, 0)) (detFuel 9 SixDet16M [1, 2, 3, 4, 6, 7, 8, 9, 10] 2)) ([])))) = SixDet16S1_1_2_3_4_5_6_7_8_9_10Val
  rw [SixDet16S2_2_3_4_5_6_7_8_9_10, SixDet16S2_1_3_4_5_6_7_8_9_10, SixDet16S2_1_2_3_5_6_7_8_9_10, SixDet16S2_1_2_3_4_6_7_8_9_10]
  all_goals decide +kernel

def typedRow750 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow751 : LPoly := [(28,(0,0,0,0,0,0))]
def typedRow752 : LPoly := [(337,(0,0,0,0,0,0))]
def typedRow753 : LPoly := [(1,(-1,0,0,0,0,0)),(1,(-1,0,0,0,1,0)),(1,(0,-1,0,0,0,0)),(1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,0)),(2291,(0,0,0,0,0,0)),(1,(0,0,0,1,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,0)),(1,(1,0,0,0,-1,0)),(1,(1,0,0,0,0,0))]
def typedRow754 : LPoly := [(18,(-1,0,0,0,0,0)),(17,(-1,0,0,0,1,0)),(17,(0,-1,0,0,0,0)),(20,(0,0,-1,0,0,0)),(18,(0,0,0,-1,0,0)),(9719,(0,0,0,0,0,0)),(18,(0,0,0,1,0,0)),(20,(0,0,1,0,0,0)),(17,(0,1,0,0,0,0)),(17,(1,0,0,0,-1,0)),(18,(1,0,0,0,0,0))]
def typedRow755 : LPoly := [(1,(-1,-1,0,0,0,0)),(1,(-1,0,0,-1,0,0)),(132,(-1,0,0,0,0,0)),(119,(-1,0,0,0,1,0)),(1,(-1,0,0,1,1,0)),(1,(-1,1,0,0,1,0)),(1,(0,-1,-1,0,0,0)),(117,(0,-1,0,0,0,0)),(162,(0,0,-1,0,0,0)),(131,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,0)),(26815,(0,0,0,0,0,0)),(1,(0,0,0,0,1,0)),(131,(0,0,0,1,0,0)),(162,(0,0,1,0,0,0)),(117,(0,1,0,0,0,0)),(1,(0,1,1,0,0,0)),(1,(1,-1,0,0,-1,0)),(1,(1,0,0,-1,-1,0)),(119,(1,0,0,0,-1,0))]
def typedRow756 : LPoly := [(132,(1,0,0,0,0,0)),(1,(1,0,0,1,0,0)),(1,(1,1,0,0,0,0))]
def typedRow757 : LPoly := (typedRow755++typedRow756)
def typedRow758 : LPoly := [(12,(-1,-1,0,0,0,0)),(1,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,1,0)),(13,(-1,0,0,-1,0,0)),(510,(-1,0,0,0,0,0)),(444,(-1,0,0,0,1,0)),(12,(-1,0,0,1,1,0)),(1,(-1,0,1,0,0,0)),(1,(-1,0,1,0,1,0)),(11,(-1,1,0,0,1,0)),(14,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,0,0)),(-1,(0,-1,0,0,-1,0)),(423,(0,-1,0,0,0,0)),(1,(0,-1,0,1,0,0)),(1,(0,0,-1,-1,0,0)),(689,(0,0,-1,0,0,0)),(1,(0,0,-1,1,0,0)),(-1,(0,0,0,-1,-1,0)),(500,(0,0,0,-1,0,0))]
def typedRow759 : LPoly := [(12,(0,0,0,0,-1,0)),(48612,(0,0,0,0,0,0)),(12,(0,0,0,0,1,0)),(500,(0,0,0,1,0,0)),(-1,(0,0,0,1,1,0)),(1,(0,0,1,-1,0,0)),(689,(0,0,1,0,0,0)),(1,(0,0,1,1,0,0)),(1,(0,1,0,-1,0,0)),(423,(0,1,0,0,0,0)),(-1,(0,1,0,0,1,0)),(1,(0,1,0,1,0,0)),(14,(0,1,1,0,0,0)),(11,(1,-1,0,0,-1,0)),(1,(1,0,-1,0,-1,0)),(1,(1,0,-1,0,0,0)),(12,(1,0,0,-1,-1,0)),(444,(1,0,0,0,-1,0)),(510,(1,0,0,0,0,0)),(13,(1,0,0,1,0,0))]
def typedRow760 : LPoly := [(1,(1,0,1,0,-1,0)),(1,(1,0,1,0,0,0)),(12,(1,1,0,0,0,0))]
def typedRow761 : LPoly := (typedRow758++(typedRow759++typedRow760))
def typedRow762 : LPoly := [(1,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,-1,0,0)),(55,(-1,-1,0,0,0,0)),(10,(-1,0,-1,0,0,0)),(10,(-1,0,-1,0,1,0)),(64,(-1,0,0,-1,0,0)),(1121,(-1,0,0,0,0,0)),(953,(-1,0,0,0,1,0)),(54,(-1,0,0,1,1,0)),(10,(-1,0,1,0,0,0)),(10,(-1,0,1,0,1,0)),(47,(-1,1,0,0,1,0)),(1,(-1,1,0,1,1,0)),(1,(-1,1,1,0,1,0)),(74,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,-1,0)),(8,(0,-1,0,-1,0,0)),(-8,(0,-1,0,0,-1,0)),(869,(0,-1,0,0,0,0)),(8,(0,-1,0,1,0,0))]
def typedRow763 : LPoly := [(10,(0,0,-1,-1,0,0)),(1665,(0,0,-1,0,0,0)),(10,(0,0,-1,1,0,0)),(-9,(0,0,0,-1,-1,0)),(1082,(0,0,0,-1,0,0)),(55,(0,0,0,0,-1,0)),(57124,(0,0,0,0,0,0)),(55,(0,0,0,0,1,0)),(1082,(0,0,0,1,0,0)),(-9,(0,0,0,1,1,0)),(10,(0,0,1,-1,0,0)),(1665,(0,0,1,0,0,0)),(10,(0,0,1,1,0,0)),(8,(0,1,0,-1,0,0)),(869,(0,1,0,0,0,0)),(-8,(0,1,0,0,1,0)),(8,(0,1,0,1,0,0)),(1,(0,1,0,1,1,0)),(74,(0,1,1,0,0,0)),(1,(1,-1,-1,0,-1,0))]
def typedRow764 : LPoly := [(1,(1,-1,0,-1,-1,0)),(47,(1,-1,0,0,-1,0)),(10,(1,0,-1,0,-1,0)),(10,(1,0,-1,0,0,0)),(54,(1,0,0,-1,-1,0)),(953,(1,0,0,0,-1,0)),(1121,(1,0,0,0,0,0)),(64,(1,0,0,1,0,0)),(10,(1,0,1,0,-1,0)),(10,(1,0,1,0,0,0)),(55,(1,1,0,0,0,0)),(1,(1,1,0,1,0,0)),(1,(1,1,1,0,0,0))]
def typedRow765 : LPoly := (typedRow762++(typedRow763++typedRow764))
def typedRow766 : LPoly := [(9,(-1,-1,-1,0,0,0)),(7,(-1,-1,0,-1,0,0)),(121,(-1,-1,0,0,0,0)),(1,(-1,0,-1,-1,0,0)),(35,(-1,0,-1,0,0,0)),(37,(-1,0,-1,0,1,0)),(1,(-1,0,-1,1,1,0)),(151,(-1,0,0,-1,0,0)),(1410,(-1,0,0,0,0,0)),(1180,(-1,0,0,0,1,0)),(114,(-1,0,0,1,1,0)),(1,(-1,0,1,-1,0,0)),(35,(-1,0,1,0,0,0)),(37,(-1,0,1,0,1,0)),(1,(-1,0,1,1,1,0)),(98,(-1,1,0,0,1,0)),(6,(-1,1,0,1,1,0)),(8,(-1,1,1,0,1,0)),(1,(0,-1,-1,-1,0,0)),(-1,(0,-1,-1,0,-1,0))]
def typedRow767 : LPoly := [(187,(0,-1,-1,0,0,0)),(1,(0,-1,-1,1,0,0)),(6,(0,-1,0,-1,-1,0)),(24,(0,-1,0,-1,0,0)),(-23,(0,-1,0,0,-1,0)),(1022,(0,-1,0,0,0,0)),(24,(0,-1,0,1,0,0)),(36,(0,0,-1,-1,0,0)),(1,(0,0,-1,0,-1,0)),(2305,(0,0,-1,0,0,0)),(1,(0,0,-1,0,1,0)),(36,(0,0,-1,1,0,0)),(-27,(0,0,0,-1,-1,0)),(1333,(0,0,0,-1,0,0)),(121,(0,0,0,0,-1,0)),(41853,(0,0,0,0,0,0)),(121,(0,0,0,0,1,0)),(1333,(0,0,0,1,0,0)),(-27,(0,0,0,1,1,0)),(36,(0,0,1,-1,0,0))]
def typedRow768 : LPoly := [(1,(0,0,1,0,-1,0)),(2305,(0,0,1,0,0,0)),(1,(0,0,1,0,1,0)),(36,(0,0,1,1,0,0)),(24,(0,1,0,-1,0,0)),(1022,(0,1,0,0,0,0)),(-23,(0,1,0,0,1,0)),(24,(0,1,0,1,0,0)),(6,(0,1,0,1,1,0)),(1,(0,1,1,-1,0,0)),(187,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0)),(1,(0,1,1,1,0,0)),(8,(1,-1,-1,0,-1,0)),(6,(1,-1,0,-1,-1,0)),(98,(1,-1,0,0,-1,0)),(1,(1,0,-1,-1,-1,0)),(37,(1,0,-1,0,-1,0)),(35,(1,0,-1,0,0,0)),(1,(1,0,-1,1,0,0))]
def typedRow769 : LPoly := [(114,(1,0,0,-1,-1,0)),(1180,(1,0,0,0,-1,0)),(1410,(1,0,0,0,0,0)),(151,(1,0,0,1,0,0)),(1,(1,0,1,-1,-1,0)),(37,(1,0,1,0,-1,0)),(35,(1,0,1,0,0,0)),(1,(1,0,1,1,0,0)),(121,(1,1,0,0,0,0)),(7,(1,1,0,1,0,0)),(9,(1,1,1,0,0,0))]
def typedRow770 : LPoly := ((typedRow766++typedRow767)++(typedRow768++typedRow769))
def typedRow771 : LPoly := [(1,(-1,-1,-1,-1,0,0)),(27,(-1,-1,-1,0,0,0)),(17,(-1,-1,0,-1,0,0)),(130,(-1,-1,0,0,0,0)),(5,(-1,0,-1,-1,0,0)),(52,(-1,0,-1,0,0,0)),(62,(-1,0,-1,0,1,0)),(5,(-1,0,-1,1,1,0)),(175,(-1,0,0,-1,0,0)),(968,(-1,0,0,0,0,0)),(795,(-1,0,0,0,1,0)),(113,(-1,0,0,1,1,0)),(5,(-1,0,1,-1,0,0)),(52,(-1,0,1,0,0,0)),(62,(-1,0,1,0,1,0)),(5,(-1,0,1,1,1,0)),(102,(-1,1,0,0,1,0)),(12,(-1,1,0,1,1,0)),(22,(-1,1,1,0,1,0)),(1,(-1,1,1,1,1,0))]
def typedRow772 : LPoly := [(1,(0,-1,-1,-1,-1,0)),(5,(0,-1,-1,-1,0,0)),(-5,(0,-1,-1,0,-1,0)),(234,(0,-1,-1,0,0,0)),(5,(0,-1,-1,1,0,0)),(12,(0,-1,0,-1,-1,0)),(33,(0,-1,0,-1,0,0)),(-28,(0,-1,0,0,-1,0)),(659,(0,-1,0,0,0,0)),(33,(0,-1,0,1,0,0)),(-1,(0,0,-1,-1,-1,0)),(57,(0,0,-1,-1,0,0)),(5,(0,0,-1,0,-1,0)),(1746,(0,0,-1,0,0,0)),(5,(0,0,-1,0,1,0)),(57,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,1,0)),(-31,(0,0,0,-1,-1,0)),(883,(0,0,0,-1,0,0)),(130,(0,0,0,0,-1,0))]
def typedRow773 : LPoly := [(17754,(0,0,0,0,0,0)),(130,(0,0,0,0,1,0)),(883,(0,0,0,1,0,0)),(-31,(0,0,0,1,1,0)),(-1,(0,0,1,-1,-1,0)),(57,(0,0,1,-1,0,0)),(5,(0,0,1,0,-1,0)),(1746,(0,0,1,0,0,0)),(5,(0,0,1,0,1,0)),(57,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(33,(0,1,0,-1,0,0)),(659,(0,1,0,0,0,0)),(-28,(0,1,0,0,1,0)),(33,(0,1,0,1,0,0)),(12,(0,1,0,1,1,0)),(5,(0,1,1,-1,0,0)),(234,(0,1,1,0,0,0)),(-5,(0,1,1,0,1,0)),(5,(0,1,1,1,0,0))]
def typedRow774 : LPoly := [(1,(0,1,1,1,1,0)),(1,(1,-1,-1,-1,-1,0)),(22,(1,-1,-1,0,-1,0)),(12,(1,-1,0,-1,-1,0)),(102,(1,-1,0,0,-1,0)),(5,(1,0,-1,-1,-1,0)),(62,(1,0,-1,0,-1,0)),(52,(1,0,-1,0,0,0)),(5,(1,0,-1,1,0,0)),(113,(1,0,0,-1,-1,0)),(795,(1,0,0,0,-1,0)),(968,(1,0,0,0,0,0)),(175,(1,0,0,1,0,0)),(5,(1,0,1,-1,-1,0)),(62,(1,0,1,0,-1,0)),(52,(1,0,1,0,0,0)),(5,(1,0,1,1,0,0)),(130,(1,1,0,0,0,0)),(17,(1,1,0,1,0,0)),(27,(1,1,1,0,0,0))]
def typedRow775 : LPoly := [(1,(1,1,1,1,0,0))]
def typedRow776 : LPoly := ((typedRow771++typedRow772)++(typedRow773++(typedRow774++typedRow775)))
def typedRow777 : LPoly := [(4,(-1,-1,-1,-1,0,0)),(31,(-1,-1,-1,0,0,0)),(16,(-1,-1,0,-1,0,0)),(61,(-1,-1,0,0,0,0)),(7,(-1,0,-1,-1,0,0)),(31,(-1,0,-1,0,0,0)),(45,(-1,0,-1,0,1,0)),(7,(-1,0,-1,1,1,0)),(89,(-1,0,0,-1,0,0)),(324,(-1,0,0,0,0,0)),(251,(-1,0,0,0,1,0)),(44,(-1,0,0,1,1,0)),(7,(-1,0,1,-1,0,0)),(31,(-1,0,1,0,0,0)),(45,(-1,0,1,0,1,0)),(7,(-1,0,1,1,1,0)),(48,(-1,1,0,0,1,0)),(9,(-1,1,0,1,1,0)),(24,(-1,1,1,0,1,0)),(3,(-1,1,1,1,1,0))]
def typedRow778 : LPoly := [(3,(0,-1,-1,-1,-1,0)),(8,(0,-1,-1,-1,0,0)),(-7,(0,-1,-1,0,-1,0)),(133,(0,-1,-1,0,0,0)),(8,(0,-1,-1,1,0,0)),(9,(0,-1,0,-1,-1,0)),(20,(0,-1,0,-1,0,0)),(-13,(0,-1,0,0,-1,0)),(211,(0,-1,0,0,0,0)),(20,(0,-1,0,1,0,0)),(-2,(0,0,-1,-1,-1,0)),(38,(0,0,-1,-1,0,0)),(7,(0,0,-1,0,-1,0)),(644,(0,0,-1,0,0,0)),(7,(0,0,-1,0,1,0)),(38,(0,0,-1,1,0,0)),(-2,(0,0,-1,1,1,0)),(-10,(0,0,0,-1,-1,0)),(271,(0,0,0,-1,0,0)),(61,(0,0,0,0,-1,0))]
def typedRow779 : LPoly := [(3795,(0,0,0,0,0,0)),(61,(0,0,0,0,1,0)),(271,(0,0,0,1,0,0)),(-10,(0,0,0,1,1,0)),(-2,(0,0,1,-1,-1,0)),(38,(0,0,1,-1,0,0)),(7,(0,0,1,0,-1,0)),(644,(0,0,1,0,0,0)),(7,(0,0,1,0,1,0)),(38,(0,0,1,1,0,0)),(-2,(0,0,1,1,1,0)),(20,(0,1,0,-1,0,0)),(211,(0,1,0,0,0,0)),(-13,(0,1,0,0,1,0)),(20,(0,1,0,1,0,0)),(9,(0,1,0,1,1,0)),(8,(0,1,1,-1,0,0)),(133,(0,1,1,0,0,0)),(-7,(0,1,1,0,1,0)),(8,(0,1,1,1,0,0))]
def typedRow780 : LPoly := [(3,(0,1,1,1,1,0)),(3,(1,-1,-1,-1,-1,0)),(24,(1,-1,-1,0,-1,0)),(9,(1,-1,0,-1,-1,0)),(48,(1,-1,0,0,-1,0)),(7,(1,0,-1,-1,-1,0)),(45,(1,0,-1,0,-1,0)),(31,(1,0,-1,0,0,0)),(7,(1,0,-1,1,0,0)),(44,(1,0,0,-1,-1,0)),(251,(1,0,0,0,-1,0)),(324,(1,0,0,0,0,0)),(89,(1,0,0,1,0,0)),(7,(1,0,1,-1,-1,0)),(45,(1,0,1,0,-1,0)),(31,(1,0,1,0,0,0)),(7,(1,0,1,1,0,0)),(61,(1,1,0,0,0,0)),(16,(1,1,0,1,0,0)),(31,(1,1,1,0,0,0))]
def typedRow781 : LPoly := [(4,(1,1,1,1,0,0))]
def typedRow782 : LPoly := ((typedRow777++typedRow778)++(typedRow779++(typedRow780++typedRow781)))
def typedRow783 : LPoly := [(4,(-1,-1,-1,-1,0,0)),(10,(-1,-1,-1,0,0,0)),(4,(-1,-1,0,-1,0,0)),(10,(-1,-1,0,0,0,0)),(2,(-1,0,-1,-1,0,0)),(6,(-1,0,-1,0,0,0)),(10,(-1,0,-1,0,1,0)),(2,(-1,0,-1,1,1,0)),(14,(-1,0,0,-1,0,0)),(40,(-1,0,0,0,0,0)),(26,(-1,0,0,0,1,0)),(4,(-1,0,0,1,1,0)),(2,(-1,0,1,-1,0,0)),(6,(-1,0,1,0,0,0)),(10,(-1,0,1,0,1,0)),(2,(-1,0,1,1,1,0)),(8,(-1,1,0,0,1,0)),(2,(-1,1,0,1,1,0)),(8,(-1,1,1,0,1,0)),(2,(-1,1,1,1,1,0))]
def typedRow784 : LPoly := [(2,(0,-1,-1,-1,-1,0)),(4,(0,-1,-1,-1,0,0)),(-2,(0,-1,-1,0,-1,0)),(26,(0,-1,-1,0,0,0)),(4,(0,-1,-1,1,0,0)),(2,(0,-1,0,-1,-1,0)),(4,(0,-1,0,-1,0,0)),(-2,(0,-1,0,0,-1,0)),(26,(0,-1,0,0,0,0)),(4,(0,-1,0,1,0,0)),(8,(0,0,-1,-1,0,0)),(2,(0,0,-1,0,-1,0)),(88,(0,0,-1,0,0,0)),(2,(0,0,-1,0,1,0)),(8,(0,0,-1,1,0,0)),(26,(0,0,0,-1,0,0)),(10,(0,0,0,0,-1,0)),(294,(0,0,0,0,0,0)),(10,(0,0,0,0,1,0)),(26,(0,0,0,1,0,0))]
def typedRow785 : LPoly := [(8,(0,0,1,-1,0,0)),(2,(0,0,1,0,-1,0)),(88,(0,0,1,0,0,0)),(2,(0,0,1,0,1,0)),(8,(0,0,1,1,0,0)),(4,(0,1,0,-1,0,0)),(26,(0,1,0,0,0,0)),(-2,(0,1,0,0,1,0)),(4,(0,1,0,1,0,0)),(2,(0,1,0,1,1,0)),(4,(0,1,1,-1,0,0)),(26,(0,1,1,0,0,0)),(-2,(0,1,1,0,1,0)),(4,(0,1,1,1,0,0)),(2,(0,1,1,1,1,0)),(2,(1,-1,-1,-1,-1,0)),(8,(1,-1,-1,0,-1,0)),(2,(1,-1,0,-1,-1,0)),(8,(1,-1,0,0,-1,0)),(2,(1,0,-1,-1,-1,0))]
def typedRow786 : LPoly := [(10,(1,0,-1,0,-1,0)),(6,(1,0,-1,0,0,0)),(2,(1,0,-1,1,0,0)),(4,(1,0,0,-1,-1,0)),(26,(1,0,0,0,-1,0)),(40,(1,0,0,0,0,0)),(14,(1,0,0,1,0,0)),(2,(1,0,1,-1,-1,0)),(10,(1,0,1,0,-1,0)),(6,(1,0,1,0,0,0)),(2,(1,0,1,1,0,0)),(10,(1,1,0,0,0,0)),(4,(1,1,0,1,0,0)),(10,(1,1,1,0,0,0)),(4,(1,1,1,1,0,0))]
def typedRow787 : LPoly := ((typedRow783++typedRow784)++(typedRow785++typedRow786))
def SixDet16RootTerm0Val : UPoly := [(0,typedRow750),(1,typedRow751),(2,typedRow752),(3,typedRow753),(4,typedRow754),(5,typedRow757),(6,typedRow761),(7,typedRow765),(8,typedRow770),(9,typedRow776),(10,typedRow782),(11,typedRow787)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16RootTerm0Eq : mulEntry (Entry.diag 2) SixDet16S1_1_2_3_4_5_6_7_8_9_10Val = SixDet16RootTerm0Val := by decide +kernel

def typedRow788 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow789 : LPoly := [(1,(0,0,0,-1,0,1)),(-23,(0,0,0,0,0,0))]
def typedRow790 : LPoly := [(19,(0,0,0,-1,0,1)),(-219,(0,0,0,0,0,0))]
def typedRow791 : LPoly := [(1,(-1,0,0,-1,1,1)),(-1,(-1,0,0,0,0,0)),(-1,(-1,0,0,0,1,0)),(-1,(0,-1,0,0,0,0)),(-1,(0,0,-1,0,0,0)),(144,(0,0,0,-1,0,1)),(-1123,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(-1,(0,0,1,0,0,0)),(-1,(0,1,0,0,0,0)),(-1,(1,0,0,0,-1,0)),(-1,(1,0,0,0,0,0))]
def typedRow792 : LPoly := [(1,(-1,0,0,-1,0,1)),(13,(-1,0,0,-1,1,1)),(-13,(-1,0,0,0,0,0)),(-13,(-1,0,0,0,1,0)),(-1,(-1,0,0,0,1,1)),(1,(0,-1,0,-1,0,1)),(-12,(0,-1,0,0,0,0)),(1,(0,0,-1,-1,0,1)),(-15,(0,0,-1,0,0,0)),(560,(0,0,0,-1,0,1)),(-3378,(0,0,0,0,0,0)),(14,(0,0,0,0,0,1)),(1,(0,0,1,-1,0,1)),(-15,(0,0,1,0,0,0)),(1,(0,1,0,-1,0,1)),(-12,(0,1,0,0,0,0)),(1,(1,0,0,-1,0,1)),(-13,(1,0,0,0,-1,0)),(-13,(1,0,0,0,0,0))]
def typedRow793 : LPoly := [(-1,(-1,-1,0,0,0,0)),(10,(-1,0,0,-1,0,1)),(64,(-1,0,0,-1,1,1)),(-63,(-1,0,0,0,0,0)),(-64,(-1,0,0,0,1,0)),(-10,(-1,0,0,0,1,1)),(1,(-1,1,0,-1,1,1)),(-1,(-1,1,0,0,1,0)),(-1,(0,-1,-1,0,0,0)),(8,(0,-1,0,-1,0,1)),(-54,(0,-1,0,0,0,0)),(11,(0,0,-1,-1,0,1)),(-84,(0,0,-1,0,0,0)),(1198,(0,0,0,-1,0,1)),(1,(0,0,0,-1,1,1)),(-1,(0,0,0,0,-1,0)),(-6087,(0,0,0,0,0,0)),(72,(0,0,0,0,0,1)),(-1,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1))]
def typedRow794 : LPoly := [(11,(0,0,1,-1,0,1)),(-84,(0,0,1,0,0,0)),(8,(0,1,0,-1,0,1)),(-54,(0,1,0,0,0,0)),(-1,(0,1,1,0,0,0)),(-1,(1,-1,0,0,-1,0)),(10,(1,0,0,-1,0,1)),(-64,(1,0,0,0,-1,0)),(-63,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1)),(-1,(1,1,0,0,0,0))]
def typedRow795 : LPoly := (typedRow793++typedRow794)
def typedRow796 : LPoly := [(1,(-1,-1,0,-1,0,1)),(-7,(-1,-1,0,0,0,0)),(1,(-1,0,-1,-1,1,1)),(-1,(-1,0,-1,0,0,0)),(-1,(-1,0,-1,0,1,0)),(34,(-1,0,0,-1,0,1)),(149,(-1,0,0,-1,1,1)),(-143,(-1,0,0,0,0,0)),(-149,(-1,0,0,0,1,0)),(-34,(-1,0,0,0,1,1)),(1,(-1,0,1,-1,1,1)),(-1,(-1,0,1,0,0,0)),(-1,(-1,0,1,0,1,0)),(7,(-1,1,0,-1,1,1)),(-7,(-1,1,0,0,1,0)),(-1,(-1,1,0,0,1,1)),(1,(0,-1,-1,-1,0,1)),(-9,(0,-1,-1,0,0,0)),(21,(0,-1,0,-1,0,1)),(1,(0,-1,0,0,-1,0))]
def typedRow797 : LPoly := [(-114,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(41,(0,0,-1,-1,0,1)),(-220,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(1407,(0,0,0,-1,0,1)),(8,(0,0,0,-1,1,1)),(-8,(0,0,0,0,-1,0)),(-6441,(0,0,0,0,0,0)),(169,(0,0,0,0,0,1)),(-8,(0,0,0,0,1,0)),(8,(0,0,0,0,1,1)),(41,(0,0,1,-1,0,1)),(-220,(0,0,1,0,0,0)),(1,(0,0,1,0,0,1)),(21,(0,1,0,-1,0,1)),(-1,(0,1,0,-1,1,1)),(-114,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(1,(0,1,0,0,1,0))]
def typedRow798 : LPoly := [(-1,(0,1,0,0,1,1)),(1,(0,1,1,-1,0,1)),(-9,(0,1,1,0,0,0)),(-7,(1,-1,0,0,-1,0)),(-1,(1,0,-1,0,-1,0)),(-1,(1,0,-1,0,0,0)),(34,(1,0,0,-1,0,1)),(-149,(1,0,0,0,-1,0)),(-143,(1,0,0,0,0,0)),(9,(1,0,0,0,0,1)),(-1,(1,0,1,0,-1,0)),(-1,(1,0,1,0,0,0)),(1,(1,1,0,-1,0,1)),(-7,(1,1,0,0,0,0))]
def typedRow799 : LPoly := (typedRow796++(typedRow797++typedRow798))
def typedRow800 : LPoly := [(-1,(-1,-1,-1,0,0,0)),(4,(-1,-1,0,-1,0,1)),(-16,(-1,-1,0,0,0,0)),(1,(-1,0,-1,-1,0,1)),(6,(-1,0,-1,-1,1,1)),(-5,(-1,0,-1,0,0,0)),(-6,(-1,0,-1,0,1,0)),(-1,(-1,0,-1,0,1,1)),(49,(-1,0,0,-1,0,1)),(166,(-1,0,0,-1,1,1)),(-157,(-1,0,0,0,0,0)),(-166,(-1,0,0,0,1,0)),(-46,(-1,0,0,0,1,1)),(1,(-1,0,1,-1,0,1)),(6,(-1,0,1,-1,1,1)),(-5,(-1,0,1,0,0,0)),(-6,(-1,0,1,0,1,0)),(-1,(-1,0,1,0,1,1)),(16,(-1,1,0,-1,1,1)),(-16,(-1,1,0,0,1,0))]
def typedRow801 : LPoly := [(-4,(-1,1,0,0,1,1)),(1,(-1,1,1,-1,1,1)),(-1,(-1,1,1,0,1,0)),(5,(0,-1,-1,-1,0,1)),(-26,(0,-1,-1,0,0,0)),(21,(0,-1,0,-1,0,1)),(4,(0,-1,0,0,-1,0)),(-116,(0,-1,0,0,0,0)),(4,(0,-1,0,0,0,1)),(62,(0,0,-1,-1,0,1)),(-276,(0,0,-1,0,0,0)),(6,(0,0,-1,0,0,1)),(859,(0,0,0,-1,0,1)),(20,(0,0,0,-1,1,1)),(-20,(0,0,0,0,-1,0)),(-3763,(0,0,0,0,0,0)),(182,(0,0,0,0,0,1)),(-20,(0,0,0,0,1,0)),(20,(0,0,0,0,1,1)),(62,(0,0,1,-1,0,1))]
def typedRow802 : LPoly := [(-276,(0,0,1,0,0,0)),(6,(0,0,1,0,0,1)),(21,(0,1,0,-1,0,1)),(-4,(0,1,0,-1,1,1)),(-116,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(4,(0,1,0,0,1,0)),(-5,(0,1,0,0,1,1)),(5,(0,1,1,-1,0,1)),(-26,(0,1,1,0,0,0)),(-1,(1,-1,-1,0,-1,0)),(-16,(1,-1,0,0,-1,0)),(1,(1,0,-1,-1,0,1)),(-6,(1,0,-1,0,-1,0)),(-5,(1,0,-1,0,0,0)),(49,(1,0,0,-1,0,1)),(-166,(1,0,0,0,-1,0)),(-157,(1,0,0,0,0,0)),(25,(1,0,0,0,0,1)),(1,(1,0,1,-1,0,1))]
def typedRow803 : LPoly := [(-6,(1,0,1,0,-1,0)),(-5,(1,0,1,0,0,0)),(4,(1,1,0,-1,0,1)),(-16,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(-1,(1,1,1,0,0,0))]
def typedRow804 : LPoly := ((typedRow800++typedRow801)++(typedRow802++typedRow803))
def typedRow805 : LPoly := [(1,(-1,-1,-1,-1,0,1)),(-4,(-1,-1,-1,0,0,0)),(4,(-1,-1,0,-1,0,1)),(-13,(-1,-1,0,0,0,0)),(2,(-1,0,-1,-1,0,1)),(10,(-1,0,-1,-1,1,1)),(-6,(-1,0,-1,0,0,0)),(-10,(-1,0,-1,0,1,0)),(-3,(-1,0,-1,0,1,1)),(30,(-1,0,0,-1,0,1)),(78,(-1,0,0,-1,1,1)),(-78,(-1,0,0,0,0,0)),(-78,(-1,0,0,0,1,0)),(-21,(-1,0,0,0,1,1)),(2,(-1,0,1,-1,0,1)),(10,(-1,0,1,-1,1,1)),(-6,(-1,0,1,0,0,0)),(-10,(-1,0,1,0,1,0)),(-3,(-1,0,1,0,1,1)),(13,(-1,1,0,-1,1,1))]
def typedRow806 : LPoly := [(-13,(-1,1,0,0,1,0)),(-4,(-1,1,0,0,1,1)),(4,(-1,1,1,-1,1,1)),(-4,(-1,1,1,0,1,0)),(-1,(-1,1,1,0,1,1)),(5,(0,-1,-1,-1,0,1)),(1,(0,-1,-1,0,-1,0)),(-27,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1)),(8,(0,-1,0,-1,0,1)),(4,(0,-1,0,0,-1,0)),(-54,(0,-1,0,0,0,0)),(4,(0,-1,0,0,0,1)),(37,(0,0,-1,-1,0,1)),(1,(0,0,-1,-1,1,1)),(-1,(0,0,-1,0,-1,0)),(-154,(0,0,-1,0,0,0)),(9,(0,0,-1,0,0,1)),(-1,(0,0,-1,0,1,0)),(1,(0,0,-1,0,1,1))]
def typedRow807 : LPoly := [(240,(0,0,0,-1,0,1)),(18,(0,0,0,-1,1,1)),(-18,(0,0,0,0,-1,0)),(-1064,(0,0,0,0,0,0)),(79,(0,0,0,0,0,1)),(-18,(0,0,0,0,1,0)),(18,(0,0,0,0,1,1)),(37,(0,0,1,-1,0,1)),(1,(0,0,1,-1,1,1)),(-1,(0,0,1,0,-1,0)),(-154,(0,0,1,0,0,0)),(9,(0,0,1,0,0,1)),(-1,(0,0,1,0,1,0)),(1,(0,0,1,0,1,1)),(8,(0,1,0,-1,0,1)),(-4,(0,1,0,-1,1,1)),(-54,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(4,(0,1,0,0,1,0)),(-7,(0,1,0,0,1,1))]
def typedRow808 : LPoly := [(5,(0,1,1,-1,0,1)),(-1,(0,1,1,-1,1,1)),(-27,(0,1,1,0,0,0)),(1,(0,1,1,0,0,1)),(1,(0,1,1,0,1,0)),(-1,(0,1,1,0,1,1)),(-4,(1,-1,-1,0,-1,0)),(-13,(1,-1,0,0,-1,0)),(2,(1,0,-1,-1,0,1)),(-10,(1,0,-1,0,-1,0)),(-6,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(30,(1,0,0,-1,0,1)),(-78,(1,0,0,0,-1,0)),(-78,(1,0,0,0,0,0)),(24,(1,0,0,0,0,1)),(2,(1,0,1,-1,0,1)),(-10,(1,0,1,0,-1,0)),(-6,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1))]
def typedRow809 : LPoly := [(4,(1,1,0,-1,0,1)),(-13,(1,1,0,0,0,0)),(3,(1,1,0,0,0,1)),(1,(1,1,1,-1,0,1)),(-4,(1,1,1,0,0,0))]
def typedRow810 : LPoly := ((typedRow805++typedRow806)++(typedRow807++(typedRow808++typedRow809)))
def typedRow811 : LPoly := [(1,(-1,-1,-1,-1,0,1)),(-3,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,-1,0,1)),(-3,(-1,-1,0,0,0,0)),(1,(-1,0,-1,-1,0,1)),(4,(-1,0,-1,-1,1,1)),(-2,(-1,0,-1,0,0,0)),(-4,(-1,0,-1,0,1,0)),(-1,(-1,0,-1,0,1,1)),(6,(-1,0,0,-1,0,1)),(11,(-1,0,0,-1,1,1)),(-13,(-1,0,0,0,0,0)),(-11,(-1,0,0,0,1,0)),(-2,(-1,0,0,0,1,1)),(1,(-1,0,1,-1,0,1)),(4,(-1,0,1,-1,1,1)),(-2,(-1,0,1,0,0,0)),(-4,(-1,0,1,0,1,0)),(-1,(-1,0,1,0,1,1)),(3,(-1,1,0,-1,1,1))]
def typedRow812 : LPoly := [(-3,(-1,1,0,0,1,0)),(-1,(-1,1,0,0,1,1)),(3,(-1,1,1,-1,1,1)),(-3,(-1,1,1,0,1,0)),(-1,(-1,1,1,0,1,1)),(1,(0,-1,-1,-1,0,1)),(1,(0,-1,-1,0,-1,0)),(-9,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1)),(1,(0,-1,0,-1,0,1)),(1,(0,-1,0,0,-1,0)),(-9,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(7,(0,0,-1,-1,0,1)),(1,(0,0,-1,-1,1,1)),(-1,(0,0,-1,0,-1,0)),(-30,(0,0,-1,0,0,0)),(3,(0,0,-1,0,0,1)),(-1,(0,0,-1,0,1,0)),(1,(0,0,-1,0,1,1))]
def typedRow813 : LPoly := [(22,(0,0,0,-1,0,1)),(5,(0,0,0,-1,1,1)),(-5,(0,0,0,0,-1,0)),(-104,(0,0,0,0,0,0)),(10,(0,0,0,0,0,1)),(-5,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(7,(0,0,1,-1,0,1)),(1,(0,0,1,-1,1,1)),(-1,(0,0,1,0,-1,0)),(-30,(0,0,1,0,0,0)),(3,(0,0,1,0,0,1)),(-1,(0,0,1,0,1,0)),(1,(0,0,1,0,1,1)),(1,(0,1,0,-1,0,1)),(-1,(0,1,0,-1,1,1)),(-9,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(1,(0,1,0,0,1,0)),(-2,(0,1,0,0,1,1))]
def typedRow814 : LPoly := [(1,(0,1,1,-1,0,1)),(-1,(0,1,1,-1,1,1)),(-9,(0,1,1,0,0,0)),(1,(0,1,1,0,0,1)),(1,(0,1,1,0,1,0)),(-2,(0,1,1,0,1,1)),(-3,(1,-1,-1,0,-1,0)),(-3,(1,-1,0,0,-1,0)),(1,(1,0,-1,-1,0,1)),(-4,(1,0,-1,0,-1,0)),(-2,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(6,(1,0,0,-1,0,1)),(-11,(1,0,0,0,-1,0)),(-13,(1,0,0,0,0,0)),(6,(1,0,0,0,0,1)),(1,(1,0,1,-1,0,1)),(-4,(1,0,1,0,-1,0)),(-2,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1))]
def typedRow815 : LPoly := [(1,(1,1,0,-1,0,1)),(-3,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(1,(1,1,1,-1,0,1)),(-3,(1,1,1,0,0,0)),(1,(1,1,1,0,0,1))]
def typedRow816 : LPoly := ((typedRow811++typedRow812)++(typedRow813++(typedRow814++typedRow815)))
def SixDet16RootTerm1Val : UPoly := [(2,typedRow788),(3,typedRow789),(4,typedRow790),(5,typedRow791),(6,typedRow792),(7,typedRow795),(8,typedRow799),(9,typedRow804),(10,typedRow810),(11,typedRow816)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16RootTerm1Eq : negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) SixDet16S1_0_2_3_4_5_6_7_8_9_10Val) = SixDet16RootTerm1Val := by decide +kernel

def typedRow817 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow818 : LPoly := [(-23,(0,0,0,0,0,0)),(1,(0,0,0,1,0,-1))]
def typedRow819 : LPoly := [(-219,(0,0,0,0,0,0)),(19,(0,0,0,1,0,-1))]
def typedRow820 : LPoly := [(-1,(-1,0,0,0,0,0)),(-1,(0,-1,0,0,0,0)),(-1,(0,0,-1,0,0,0)),(-1,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,-1)),(-1122,(0,0,0,0,0,0)),(144,(0,0,0,1,0,-1)),(-1,(0,0,0,1,0,0)),(-1,(0,0,1,0,0,0)),(-1,(0,1,0,0,0,0)),(-1,(1,0,0,0,0,0)),(1,(1,0,0,1,-1,-1))]
def typedRow821 : LPoly := [(-13,(-1,0,0,0,0,0)),(1,(-1,0,0,1,0,-1)),(-12,(0,-1,0,0,0,0)),(1,(0,-1,0,1,0,-1)),(-15,(0,0,-1,0,0,0)),(1,(0,0,-1,1,0,-1)),(-14,(0,0,0,-1,0,0)),(14,(0,0,0,0,0,-1)),(-3365,(0,0,0,0,0,0)),(560,(0,0,0,1,0,-1)),(-14,(0,0,0,1,0,0)),(-15,(0,0,1,0,0,0)),(1,(0,0,1,1,0,-1)),(-12,(0,1,0,0,0,0)),(1,(0,1,0,1,0,-1)),(-1,(1,0,0,0,-1,-1)),(-13,(1,0,0,0,0,0)),(13,(1,0,0,1,-1,-1)),(1,(1,0,0,1,0,-1))]
def typedRow822 : LPoly := [(-1,(-1,-1,0,0,0,0)),(-1,(-1,0,0,-1,0,0)),(1,(-1,0,0,0,0,-1)),(-63,(-1,0,0,0,0,0)),(10,(-1,0,0,1,0,-1)),(-1,(0,-1,-1,0,0,0)),(-53,(0,-1,0,0,0,0)),(8,(0,-1,0,1,0,-1)),(-84,(0,0,-1,0,0,0)),(11,(0,0,-1,1,0,-1)),(-72,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,-1)),(72,(0,0,0,0,0,-1)),(-6023,(0,0,0,0,0,0)),(1,(0,0,0,1,-1,-1)),(1198,(0,0,0,1,0,-1)),(-72,(0,0,0,1,0,0)),(-84,(0,0,1,0,0,0)),(11,(0,0,1,1,0,-1)),(-53,(0,1,0,0,0,0))]
def typedRow823 : LPoly := [(8,(0,1,0,1,0,-1)),(-1,(0,1,1,0,0,0)),(1,(1,-1,0,1,-1,-1)),(-10,(1,0,0,0,-1,-1)),(-63,(1,0,0,0,0,0)),(64,(1,0,0,1,-1,-1)),(10,(1,0,0,1,0,-1)),(-1,(1,0,0,1,0,0)),(-1,(1,1,0,0,0,0))]
def typedRow824 : LPoly := (typedRow822++typedRow823)
def typedRow825 : LPoly := [(-7,(-1,-1,0,0,0,0)),(1,(-1,-1,0,1,0,-1)),(-1,(-1,0,-1,0,0,0)),(-9,(-1,0,0,-1,0,0)),(9,(-1,0,0,0,0,-1)),(-142,(-1,0,0,0,0,0)),(34,(-1,0,0,1,0,-1)),(-1,(-1,0,1,0,0,0)),(-9,(0,-1,-1,0,0,0)),(1,(0,-1,-1,1,0,-1)),(-1,(0,-1,0,-1,0,0)),(-1,(0,-1,0,0,-1,-1)),(1,(0,-1,0,0,0,-1)),(-107,(0,-1,0,0,0,0)),(-1,(0,-1,0,1,-1,-1)),(21,(0,-1,0,1,0,-1)),(-1,(0,-1,0,1,0,0)),(-1,(0,0,-1,-1,0,0)),(1,(0,0,-1,0,0,-1)),(-220,(0,0,-1,0,0,0))]
def typedRow826 : LPoly := [(41,(0,0,-1,1,0,-1)),(-1,(0,0,-1,1,0,0)),(-169,(0,0,0,-1,0,0)),(8,(0,0,0,0,-1,-1)),(169,(0,0,0,0,0,-1)),(-6293,(0,0,0,0,0,0)),(8,(0,0,0,1,-1,-1)),(1407,(0,0,0,1,0,-1)),(-169,(0,0,0,1,0,0)),(-1,(0,0,1,-1,0,0)),(1,(0,0,1,0,0,-1)),(-220,(0,0,1,0,0,0)),(41,(0,0,1,1,0,-1)),(-1,(0,0,1,1,0,0)),(-1,(0,1,0,-1,0,0)),(1,(0,1,0,0,0,-1)),(-107,(0,1,0,0,0,0)),(21,(0,1,0,1,0,-1)),(-1,(0,1,0,1,0,0)),(-9,(0,1,1,0,0,0))]
def typedRow827 : LPoly := [(1,(0,1,1,1,0,-1)),(-1,(1,-1,0,0,-1,-1)),(7,(1,-1,0,1,-1,-1)),(-1,(1,0,-1,0,0,0)),(1,(1,0,-1,1,-1,-1)),(-34,(1,0,0,0,-1,-1)),(-142,(1,0,0,0,0,0)),(149,(1,0,0,1,-1,-1)),(34,(1,0,0,1,0,-1)),(-9,(1,0,0,1,0,0)),(-1,(1,0,1,0,0,0)),(1,(1,0,1,1,-1,-1)),(-7,(1,1,0,0,0,0)),(1,(1,1,0,1,0,-1))]
def typedRow828 : LPoly := (typedRow825++(typedRow826++typedRow827))
def typedRow829 : LPoly := [(-1,(-1,-1,-1,0,0,0)),(-1,(-1,-1,0,-1,0,0)),(1,(-1,-1,0,0,0,-1)),(-15,(-1,-1,0,0,0,0)),(4,(-1,-1,0,1,0,-1)),(-5,(-1,0,-1,0,0,0)),(1,(-1,0,-1,1,0,-1)),(-25,(-1,0,0,-1,0,0)),(25,(-1,0,0,0,0,-1)),(-152,(-1,0,0,0,0,0)),(49,(-1,0,0,1,0,-1)),(-5,(-1,0,1,0,0,0)),(1,(-1,0,1,1,0,-1)),(-25,(0,-1,-1,0,0,0)),(5,(0,-1,-1,1,0,-1)),(-4,(0,-1,0,-1,0,0)),(-5,(0,-1,0,0,-1,-1)),(4,(0,-1,0,0,0,-1)),(-100,(0,-1,0,0,0,0)),(-4,(0,-1,0,1,-1,-1))]
def typedRow830 : LPoly := [(21,(0,-1,0,1,0,-1)),(-4,(0,-1,0,1,0,0)),(-6,(0,0,-1,-1,0,0)),(6,(0,0,-1,0,0,-1)),(-276,(0,0,-1,0,0,0)),(62,(0,0,-1,1,0,-1)),(-6,(0,0,-1,1,0,0)),(-182,(0,0,0,-1,0,0)),(20,(0,0,0,0,-1,-1)),(182,(0,0,0,0,0,-1)),(-3603,(0,0,0,0,0,0)),(20,(0,0,0,1,-1,-1)),(859,(0,0,0,1,0,-1)),(-182,(0,0,0,1,0,0)),(-6,(0,0,1,-1,0,0)),(6,(0,0,1,0,0,-1)),(-276,(0,0,1,0,0,0)),(62,(0,0,1,1,0,-1)),(-6,(0,0,1,1,0,0)),(-4,(0,1,0,-1,0,0))]
def typedRow831 : LPoly := [(4,(0,1,0,0,0,-1)),(-100,(0,1,0,0,0,0)),(21,(0,1,0,1,0,-1)),(-4,(0,1,0,1,0,0)),(-25,(0,1,1,0,0,0)),(5,(0,1,1,1,0,-1)),(1,(1,-1,-1,1,-1,-1)),(-4,(1,-1,0,0,-1,-1)),(16,(1,-1,0,1,-1,-1)),(-1,(1,0,-1,0,-1,-1)),(-5,(1,0,-1,0,0,0)),(6,(1,0,-1,1,-1,-1)),(1,(1,0,-1,1,0,-1)),(-46,(1,0,0,0,-1,-1)),(-152,(1,0,0,0,0,0)),(166,(1,0,0,1,-1,-1)),(49,(1,0,0,1,0,-1)),(-25,(1,0,0,1,0,0)),(-1,(1,0,1,0,-1,-1)),(-5,(1,0,1,0,0,0))]
def typedRow832 : LPoly := [(6,(1,0,1,1,-1,-1)),(1,(1,0,1,1,0,-1)),(-15,(1,1,0,0,0,0)),(4,(1,1,0,1,0,-1)),(-1,(1,1,0,1,0,0)),(-1,(1,1,1,0,0,0))]
def typedRow833 : LPoly := ((typedRow829++typedRow830)++(typedRow831++typedRow832))
def typedRow834 : LPoly := [(-4,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,1,0,-1)),(-3,(-1,-1,0,-1,0,0)),(3,(-1,-1,0,0,0,-1)),(-10,(-1,-1,0,0,0,0)),(4,(-1,-1,0,1,0,-1)),(-1,(-1,0,-1,-1,0,0)),(1,(-1,0,-1,0,0,-1)),(-6,(-1,0,-1,0,0,0)),(2,(-1,0,-1,1,0,-1)),(-24,(-1,0,0,-1,0,0)),(24,(-1,0,0,0,0,-1)),(-72,(-1,0,0,0,0,0)),(30,(-1,0,0,1,0,-1)),(-1,(-1,0,1,-1,0,0)),(1,(-1,0,1,0,0,-1)),(-6,(-1,0,1,0,0,0)),(2,(-1,0,1,1,0,-1)),(-1,(0,-1,-1,-1,0,0)),(-1,(0,-1,-1,0,-1,-1))]
def typedRow835 : LPoly := [(1,(0,-1,-1,0,0,-1)),(-23,(0,-1,-1,0,0,0)),(-1,(0,-1,-1,1,-1,-1)),(5,(0,-1,-1,1,0,-1)),(-1,(0,-1,-1,1,0,0)),(-4,(0,-1,0,-1,0,0)),(-7,(0,-1,0,0,-1,-1)),(4,(0,-1,0,0,0,-1)),(-41,(0,-1,0,0,0,0)),(-4,(0,-1,0,1,-1,-1)),(8,(0,-1,0,1,0,-1)),(-4,(0,-1,0,1,0,0)),(-9,(0,0,-1,-1,0,0)),(1,(0,0,-1,0,-1,-1)),(9,(0,0,-1,0,0,-1)),(-153,(0,0,-1,0,0,0)),(1,(0,0,-1,1,-1,-1)),(37,(0,0,-1,1,0,-1)),(-9,(0,0,-1,1,0,0)),(-79,(0,0,0,-1,0,0))]
def typedRow836 : LPoly := [(18,(0,0,0,0,-1,-1)),(79,(0,0,0,0,0,-1)),(-995,(0,0,0,0,0,0)),(18,(0,0,0,1,-1,-1)),(240,(0,0,0,1,0,-1)),(-79,(0,0,0,1,0,0)),(-9,(0,0,1,-1,0,0)),(1,(0,0,1,0,-1,-1)),(9,(0,0,1,0,0,-1)),(-153,(0,0,1,0,0,0)),(1,(0,0,1,1,-1,-1)),(37,(0,0,1,1,0,-1)),(-9,(0,0,1,1,0,0)),(-4,(0,1,0,-1,0,0)),(4,(0,1,0,0,0,-1)),(-41,(0,1,0,0,0,0)),(8,(0,1,0,1,0,-1)),(-4,(0,1,0,1,0,0)),(-1,(0,1,1,-1,0,0)),(1,(0,1,1,0,0,-1))]
def typedRow837 : LPoly := [(-23,(0,1,1,0,0,0)),(5,(0,1,1,1,0,-1)),(-1,(0,1,1,1,0,0)),(-1,(1,-1,-1,0,-1,-1)),(4,(1,-1,-1,1,-1,-1)),(-4,(1,-1,0,0,-1,-1)),(13,(1,-1,0,1,-1,-1)),(-3,(1,0,-1,0,-1,-1)),(-6,(1,0,-1,0,0,0)),(10,(1,0,-1,1,-1,-1)),(2,(1,0,-1,1,0,-1)),(-1,(1,0,-1,1,0,0)),(-21,(1,0,0,0,-1,-1)),(-72,(1,0,0,0,0,0)),(78,(1,0,0,1,-1,-1)),(30,(1,0,0,1,0,-1)),(-24,(1,0,0,1,0,0)),(-3,(1,0,1,0,-1,-1)),(-6,(1,0,1,0,0,0)),(10,(1,0,1,1,-1,-1))]
def typedRow838 : LPoly := [(2,(1,0,1,1,0,-1)),(-1,(1,0,1,1,0,0)),(-10,(1,1,0,0,0,0)),(4,(1,1,0,1,0,-1)),(-3,(1,1,0,1,0,0)),(-4,(1,1,1,0,0,0)),(1,(1,1,1,1,0,-1))]
def typedRow839 : LPoly := ((typedRow834++typedRow835)++(typedRow836++(typedRow837++typedRow838)))
def typedRow840 : LPoly := [(-1,(-1,-1,-1,-1,0,0)),(1,(-1,-1,-1,0,0,-1)),(-2,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,1,0,-1)),(-1,(-1,-1,0,-1,0,0)),(1,(-1,-1,0,0,0,-1)),(-2,(-1,-1,0,0,0,0)),(1,(-1,-1,0,1,0,-1)),(-1,(-1,0,-1,-1,0,0)),(1,(-1,0,-1,0,0,-1)),(-2,(-1,0,-1,0,0,0)),(1,(-1,0,-1,1,0,-1)),(-6,(-1,0,0,-1,0,0)),(6,(-1,0,0,0,0,-1)),(-12,(-1,0,0,0,0,0)),(6,(-1,0,0,1,0,-1)),(-1,(-1,0,1,-1,0,0)),(1,(-1,0,1,0,0,-1)),(-2,(-1,0,1,0,0,0)),(1,(-1,0,1,1,0,-1))]
def typedRow841 : LPoly := [(-1,(0,-1,-1,-1,0,0)),(-2,(0,-1,-1,0,-1,-1)),(1,(0,-1,-1,0,0,-1)),(-6,(0,-1,-1,0,0,0)),(-1,(0,-1,-1,1,-1,-1)),(1,(0,-1,-1,1,0,-1)),(-1,(0,-1,-1,1,0,0)),(-1,(0,-1,0,-1,0,0)),(-2,(0,-1,0,0,-1,-1)),(1,(0,-1,0,0,0,-1)),(-6,(0,-1,0,0,0,0)),(-1,(0,-1,0,1,-1,-1)),(1,(0,-1,0,1,0,-1)),(-1,(0,-1,0,1,0,0)),(-3,(0,0,-1,-1,0,0)),(1,(0,0,-1,0,-1,-1)),(3,(0,0,-1,0,0,-1)),(-29,(0,0,-1,0,0,0)),(1,(0,0,-1,1,-1,-1)),(7,(0,0,-1,1,0,-1))]
def typedRow842 : LPoly := [(-3,(0,0,-1,1,0,0)),(-10,(0,0,0,-1,0,0)),(5,(0,0,0,0,-1,-1)),(10,(0,0,0,0,0,-1)),(-97,(0,0,0,0,0,0)),(5,(0,0,0,1,-1,-1)),(22,(0,0,0,1,0,-1)),(-10,(0,0,0,1,0,0)),(-3,(0,0,1,-1,0,0)),(1,(0,0,1,0,-1,-1)),(3,(0,0,1,0,0,-1)),(-29,(0,0,1,0,0,0)),(1,(0,0,1,1,-1,-1)),(7,(0,0,1,1,0,-1)),(-3,(0,0,1,1,0,0)),(-1,(0,1,0,-1,0,0)),(1,(0,1,0,0,0,-1)),(-6,(0,1,0,0,0,0)),(1,(0,1,0,1,0,-1)),(-1,(0,1,0,1,0,0))]
def typedRow843 : LPoly := [(-1,(0,1,1,-1,0,0)),(1,(0,1,1,0,0,-1)),(-6,(0,1,1,0,0,0)),(1,(0,1,1,1,0,-1)),(-1,(0,1,1,1,0,0)),(-1,(1,-1,-1,0,-1,-1)),(3,(1,-1,-1,1,-1,-1)),(-1,(1,-1,0,0,-1,-1)),(3,(1,-1,0,1,-1,-1)),(-1,(1,0,-1,0,-1,-1)),(-2,(1,0,-1,0,0,0)),(4,(1,0,-1,1,-1,-1)),(1,(1,0,-1,1,0,-1)),(-1,(1,0,-1,1,0,0)),(-2,(1,0,0,0,-1,-1)),(-12,(1,0,0,0,0,0)),(11,(1,0,0,1,-1,-1)),(6,(1,0,0,1,0,-1)),(-6,(1,0,0,1,0,0)),(-1,(1,0,1,0,-1,-1))]
def typedRow844 : LPoly := [(-2,(1,0,1,0,0,0)),(4,(1,0,1,1,-1,-1)),(1,(1,0,1,1,0,-1)),(-1,(1,0,1,1,0,0)),(-2,(1,1,0,0,0,0)),(1,(1,1,0,1,0,-1)),(-1,(1,1,0,1,0,0)),(-2,(1,1,1,0,0,0)),(1,(1,1,1,1,0,-1)),(-1,(1,1,1,1,0,0))]
def typedRow845 : LPoly := ((typedRow840++typedRow841)++(typedRow842++(typedRow843++typedRow844)))
def SixDet16RootTerm2Val : UPoly := [(2,typedRow817),(3,typedRow818),(4,typedRow819),(5,typedRow820),(6,typedRow821),(7,typedRow824),(8,typedRow828),(9,typedRow833),(10,typedRow839),(11,typedRow845)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16RootTerm2Eq : negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, -1)) SixDet16S1_0_1_2_3_4_6_7_8_9_10Val) = SixDet16RootTerm2Val := by decide +kernel

def typedRow846 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow847 : LPoly := [(-23,(0,0,0,0,0,0)),(1,(0,0,0,1,0,-1))]
def typedRow848 : LPoly := [(-219,(0,0,0,0,0,0)),(19,(0,0,0,1,0,-1))]
def typedRow849 : LPoly := [(-1,(-1,0,0,0,0,0)),(-1,(0,-1,0,0,0,0)),(-1,(0,0,-1,0,0,0)),(-1,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,-1)),(-1122,(0,0,0,0,0,0)),(144,(0,0,0,1,0,-1)),(-1,(0,0,0,1,0,0)),(-1,(0,0,1,0,0,0)),(-1,(0,1,0,0,0,0)),(-1,(1,0,0,0,0,0)),(1,(1,0,0,1,-1,-1))]
def typedRow850 : LPoly := [(-13,(-1,0,0,0,0,0)),(1,(-1,0,0,1,0,-1)),(-12,(0,-1,0,0,0,0)),(1,(0,-1,0,1,0,-1)),(-15,(0,0,-1,0,0,0)),(1,(0,0,-1,1,0,-1)),(-14,(0,0,0,-1,0,0)),(14,(0,0,0,0,0,-1)),(-3365,(0,0,0,0,0,0)),(560,(0,0,0,1,0,-1)),(-14,(0,0,0,1,0,0)),(-15,(0,0,1,0,0,0)),(1,(0,0,1,1,0,-1)),(-12,(0,1,0,0,0,0)),(1,(0,1,0,1,0,-1)),(-1,(1,0,0,0,-1,-1)),(-13,(1,0,0,0,0,0)),(13,(1,0,0,1,-1,-1)),(1,(1,0,0,1,0,-1))]
def typedRow851 : LPoly := [(-1,(-1,-1,0,0,0,0)),(-1,(-1,0,0,-1,0,0)),(1,(-1,0,0,0,0,-1)),(-63,(-1,0,0,0,0,0)),(10,(-1,0,0,1,0,-1)),(-1,(0,-1,-1,0,0,0)),(-53,(0,-1,0,0,0,0)),(8,(0,-1,0,1,0,-1)),(-84,(0,0,-1,0,0,0)),(11,(0,0,-1,1,0,-1)),(-72,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,-1)),(72,(0,0,0,0,0,-1)),(-6023,(0,0,0,0,0,0)),(1,(0,0,0,1,-1,-1)),(1198,(0,0,0,1,0,-1)),(-72,(0,0,0,1,0,0)),(-84,(0,0,1,0,0,0)),(11,(0,0,1,1,0,-1)),(-53,(0,1,0,0,0,0))]
def typedRow852 : LPoly := [(8,(0,1,0,1,0,-1)),(-1,(0,1,1,0,0,0)),(1,(1,-1,0,1,-1,-1)),(-10,(1,0,0,0,-1,-1)),(-63,(1,0,0,0,0,0)),(64,(1,0,0,1,-1,-1)),(10,(1,0,0,1,0,-1)),(-1,(1,0,0,1,0,0)),(-1,(1,1,0,0,0,0))]
def typedRow853 : LPoly := (typedRow851++typedRow852)
def typedRow854 : LPoly := [(-7,(-1,-1,0,0,0,0)),(1,(-1,-1,0,1,0,-1)),(-1,(-1,0,-1,0,0,0)),(-9,(-1,0,0,-1,0,0)),(9,(-1,0,0,0,0,-1)),(-142,(-1,0,0,0,0,0)),(34,(-1,0,0,1,0,-1)),(-1,(-1,0,1,0,0,0)),(-9,(0,-1,-1,0,0,0)),(1,(0,-1,-1,1,0,-1)),(-1,(0,-1,0,-1,0,0)),(-1,(0,-1,0,0,-1,-1)),(1,(0,-1,0,0,0,-1)),(-107,(0,-1,0,0,0,0)),(-1,(0,-1,0,1,-1,-1)),(21,(0,-1,0,1,0,-1)),(-1,(0,-1,0,1,0,0)),(-1,(0,0,-1,-1,0,0)),(1,(0,0,-1,0,0,-1)),(-220,(0,0,-1,0,0,0))]
def typedRow855 : LPoly := [(41,(0,0,-1,1,0,-1)),(-1,(0,0,-1,1,0,0)),(-169,(0,0,0,-1,0,0)),(8,(0,0,0,0,-1,-1)),(169,(0,0,0,0,0,-1)),(-6293,(0,0,0,0,0,0)),(8,(0,0,0,1,-1,-1)),(1407,(0,0,0,1,0,-1)),(-169,(0,0,0,1,0,0)),(-1,(0,0,1,-1,0,0)),(1,(0,0,1,0,0,-1)),(-220,(0,0,1,0,0,0)),(41,(0,0,1,1,0,-1)),(-1,(0,0,1,1,0,0)),(-1,(0,1,0,-1,0,0)),(1,(0,1,0,0,0,-1)),(-107,(0,1,0,0,0,0)),(21,(0,1,0,1,0,-1)),(-1,(0,1,0,1,0,0)),(-9,(0,1,1,0,0,0))]
def typedRow856 : LPoly := [(1,(0,1,1,1,0,-1)),(-1,(1,-1,0,0,-1,-1)),(7,(1,-1,0,1,-1,-1)),(-1,(1,0,-1,0,0,0)),(1,(1,0,-1,1,-1,-1)),(-34,(1,0,0,0,-1,-1)),(-142,(1,0,0,0,0,0)),(149,(1,0,0,1,-1,-1)),(34,(1,0,0,1,0,-1)),(-9,(1,0,0,1,0,0)),(-1,(1,0,1,0,0,0)),(1,(1,0,1,1,-1,-1)),(-7,(1,1,0,0,0,0)),(1,(1,1,0,1,0,-1))]
def typedRow857 : LPoly := (typedRow854++(typedRow855++typedRow856))
def typedRow858 : LPoly := [(-1,(-1,-1,-1,0,0,0)),(-1,(-1,-1,0,-1,0,0)),(1,(-1,-1,0,0,0,-1)),(-15,(-1,-1,0,0,0,0)),(4,(-1,-1,0,1,0,-1)),(-5,(-1,0,-1,0,0,0)),(1,(-1,0,-1,1,0,-1)),(-25,(-1,0,0,-1,0,0)),(25,(-1,0,0,0,0,-1)),(-152,(-1,0,0,0,0,0)),(49,(-1,0,0,1,0,-1)),(-5,(-1,0,1,0,0,0)),(1,(-1,0,1,1,0,-1)),(-25,(0,-1,-1,0,0,0)),(5,(0,-1,-1,1,0,-1)),(-4,(0,-1,0,-1,0,0)),(-5,(0,-1,0,0,-1,-1)),(4,(0,-1,0,0,0,-1)),(-100,(0,-1,0,0,0,0)),(-4,(0,-1,0,1,-1,-1))]
def typedRow859 : LPoly := [(21,(0,-1,0,1,0,-1)),(-4,(0,-1,0,1,0,0)),(-6,(0,0,-1,-1,0,0)),(6,(0,0,-1,0,0,-1)),(-276,(0,0,-1,0,0,0)),(62,(0,0,-1,1,0,-1)),(-6,(0,0,-1,1,0,0)),(-182,(0,0,0,-1,0,0)),(20,(0,0,0,0,-1,-1)),(182,(0,0,0,0,0,-1)),(-3603,(0,0,0,0,0,0)),(20,(0,0,0,1,-1,-1)),(859,(0,0,0,1,0,-1)),(-182,(0,0,0,1,0,0)),(-6,(0,0,1,-1,0,0)),(6,(0,0,1,0,0,-1)),(-276,(0,0,1,0,0,0)),(62,(0,0,1,1,0,-1)),(-6,(0,0,1,1,0,0)),(-4,(0,1,0,-1,0,0))]
def typedRow860 : LPoly := [(4,(0,1,0,0,0,-1)),(-100,(0,1,0,0,0,0)),(21,(0,1,0,1,0,-1)),(-4,(0,1,0,1,0,0)),(-25,(0,1,1,0,0,0)),(5,(0,1,1,1,0,-1)),(1,(1,-1,-1,1,-1,-1)),(-4,(1,-1,0,0,-1,-1)),(16,(1,-1,0,1,-1,-1)),(-1,(1,0,-1,0,-1,-1)),(-5,(1,0,-1,0,0,0)),(6,(1,0,-1,1,-1,-1)),(1,(1,0,-1,1,0,-1)),(-46,(1,0,0,0,-1,-1)),(-152,(1,0,0,0,0,0)),(166,(1,0,0,1,-1,-1)),(49,(1,0,0,1,0,-1)),(-25,(1,0,0,1,0,0)),(-1,(1,0,1,0,-1,-1)),(-5,(1,0,1,0,0,0))]
def typedRow861 : LPoly := [(6,(1,0,1,1,-1,-1)),(1,(1,0,1,1,0,-1)),(-15,(1,1,0,0,0,0)),(4,(1,1,0,1,0,-1)),(-1,(1,1,0,1,0,0)),(-1,(1,1,1,0,0,0))]
def typedRow862 : LPoly := ((typedRow858++typedRow859)++(typedRow860++typedRow861))
def typedRow863 : LPoly := [(-4,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,1,0,-1)),(-3,(-1,-1,0,-1,0,0)),(3,(-1,-1,0,0,0,-1)),(-10,(-1,-1,0,0,0,0)),(4,(-1,-1,0,1,0,-1)),(-1,(-1,0,-1,-1,0,0)),(1,(-1,0,-1,0,0,-1)),(-6,(-1,0,-1,0,0,0)),(2,(-1,0,-1,1,0,-1)),(-24,(-1,0,0,-1,0,0)),(24,(-1,0,0,0,0,-1)),(-72,(-1,0,0,0,0,0)),(30,(-1,0,0,1,0,-1)),(-1,(-1,0,1,-1,0,0)),(1,(-1,0,1,0,0,-1)),(-6,(-1,0,1,0,0,0)),(2,(-1,0,1,1,0,-1)),(-1,(0,-1,-1,-1,0,0)),(-1,(0,-1,-1,0,-1,-1))]
def typedRow864 : LPoly := [(1,(0,-1,-1,0,0,-1)),(-23,(0,-1,-1,0,0,0)),(-1,(0,-1,-1,1,-1,-1)),(5,(0,-1,-1,1,0,-1)),(-1,(0,-1,-1,1,0,0)),(-4,(0,-1,0,-1,0,0)),(-7,(0,-1,0,0,-1,-1)),(4,(0,-1,0,0,0,-1)),(-41,(0,-1,0,0,0,0)),(-4,(0,-1,0,1,-1,-1)),(8,(0,-1,0,1,0,-1)),(-4,(0,-1,0,1,0,0)),(-9,(0,0,-1,-1,0,0)),(1,(0,0,-1,0,-1,-1)),(9,(0,0,-1,0,0,-1)),(-153,(0,0,-1,0,0,0)),(1,(0,0,-1,1,-1,-1)),(37,(0,0,-1,1,0,-1)),(-9,(0,0,-1,1,0,0)),(-79,(0,0,0,-1,0,0))]
def typedRow865 : LPoly := [(18,(0,0,0,0,-1,-1)),(79,(0,0,0,0,0,-1)),(-995,(0,0,0,0,0,0)),(18,(0,0,0,1,-1,-1)),(240,(0,0,0,1,0,-1)),(-79,(0,0,0,1,0,0)),(-9,(0,0,1,-1,0,0)),(1,(0,0,1,0,-1,-1)),(9,(0,0,1,0,0,-1)),(-153,(0,0,1,0,0,0)),(1,(0,0,1,1,-1,-1)),(37,(0,0,1,1,0,-1)),(-9,(0,0,1,1,0,0)),(-4,(0,1,0,-1,0,0)),(4,(0,1,0,0,0,-1)),(-41,(0,1,0,0,0,0)),(8,(0,1,0,1,0,-1)),(-4,(0,1,0,1,0,0)),(-1,(0,1,1,-1,0,0)),(1,(0,1,1,0,0,-1))]
def typedRow866 : LPoly := [(-23,(0,1,1,0,0,0)),(5,(0,1,1,1,0,-1)),(-1,(0,1,1,1,0,0)),(-1,(1,-1,-1,0,-1,-1)),(4,(1,-1,-1,1,-1,-1)),(-4,(1,-1,0,0,-1,-1)),(13,(1,-1,0,1,-1,-1)),(-3,(1,0,-1,0,-1,-1)),(-6,(1,0,-1,0,0,0)),(10,(1,0,-1,1,-1,-1)),(2,(1,0,-1,1,0,-1)),(-1,(1,0,-1,1,0,0)),(-21,(1,0,0,0,-1,-1)),(-72,(1,0,0,0,0,0)),(78,(1,0,0,1,-1,-1)),(30,(1,0,0,1,0,-1)),(-24,(1,0,0,1,0,0)),(-3,(1,0,1,0,-1,-1)),(-6,(1,0,1,0,0,0)),(10,(1,0,1,1,-1,-1))]
def typedRow867 : LPoly := [(2,(1,0,1,1,0,-1)),(-1,(1,0,1,1,0,0)),(-10,(1,1,0,0,0,0)),(4,(1,1,0,1,0,-1)),(-3,(1,1,0,1,0,0)),(-4,(1,1,1,0,0,0)),(1,(1,1,1,1,0,-1))]
def typedRow868 : LPoly := ((typedRow863++typedRow864)++(typedRow865++(typedRow866++typedRow867)))
def typedRow869 : LPoly := [(-1,(-1,-1,-1,-1,0,0)),(1,(-1,-1,-1,0,0,-1)),(-2,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,1,0,-1)),(-1,(-1,-1,0,-1,0,0)),(1,(-1,-1,0,0,0,-1)),(-2,(-1,-1,0,0,0,0)),(1,(-1,-1,0,1,0,-1)),(-1,(-1,0,-1,-1,0,0)),(1,(-1,0,-1,0,0,-1)),(-2,(-1,0,-1,0,0,0)),(1,(-1,0,-1,1,0,-1)),(-6,(-1,0,0,-1,0,0)),(6,(-1,0,0,0,0,-1)),(-12,(-1,0,0,0,0,0)),(6,(-1,0,0,1,0,-1)),(-1,(-1,0,1,-1,0,0)),(1,(-1,0,1,0,0,-1)),(-2,(-1,0,1,0,0,0)),(1,(-1,0,1,1,0,-1))]
def typedRow870 : LPoly := [(-1,(0,-1,-1,-1,0,0)),(-2,(0,-1,-1,0,-1,-1)),(1,(0,-1,-1,0,0,-1)),(-6,(0,-1,-1,0,0,0)),(-1,(0,-1,-1,1,-1,-1)),(1,(0,-1,-1,1,0,-1)),(-1,(0,-1,-1,1,0,0)),(-1,(0,-1,0,-1,0,0)),(-2,(0,-1,0,0,-1,-1)),(1,(0,-1,0,0,0,-1)),(-6,(0,-1,0,0,0,0)),(-1,(0,-1,0,1,-1,-1)),(1,(0,-1,0,1,0,-1)),(-1,(0,-1,0,1,0,0)),(-3,(0,0,-1,-1,0,0)),(1,(0,0,-1,0,-1,-1)),(3,(0,0,-1,0,0,-1)),(-29,(0,0,-1,0,0,0)),(1,(0,0,-1,1,-1,-1)),(7,(0,0,-1,1,0,-1))]
def typedRow871 : LPoly := [(-3,(0,0,-1,1,0,0)),(-10,(0,0,0,-1,0,0)),(5,(0,0,0,0,-1,-1)),(10,(0,0,0,0,0,-1)),(-97,(0,0,0,0,0,0)),(5,(0,0,0,1,-1,-1)),(22,(0,0,0,1,0,-1)),(-10,(0,0,0,1,0,0)),(-3,(0,0,1,-1,0,0)),(1,(0,0,1,0,-1,-1)),(3,(0,0,1,0,0,-1)),(-29,(0,0,1,0,0,0)),(1,(0,0,1,1,-1,-1)),(7,(0,0,1,1,0,-1)),(-3,(0,0,1,1,0,0)),(-1,(0,1,0,-1,0,0)),(1,(0,1,0,0,0,-1)),(-6,(0,1,0,0,0,0)),(1,(0,1,0,1,0,-1)),(-1,(0,1,0,1,0,0))]
def typedRow872 : LPoly := [(-1,(0,1,1,-1,0,0)),(1,(0,1,1,0,0,-1)),(-6,(0,1,1,0,0,0)),(1,(0,1,1,1,0,-1)),(-1,(0,1,1,1,0,0)),(-1,(1,-1,-1,0,-1,-1)),(3,(1,-1,-1,1,-1,-1)),(-1,(1,-1,0,0,-1,-1)),(3,(1,-1,0,1,-1,-1)),(-1,(1,0,-1,0,-1,-1)),(-2,(1,0,-1,0,0,0)),(4,(1,0,-1,1,-1,-1)),(1,(1,0,-1,1,0,-1)),(-1,(1,0,-1,1,0,0)),(-2,(1,0,0,0,-1,-1)),(-12,(1,0,0,0,0,0)),(11,(1,0,0,1,-1,-1)),(6,(1,0,0,1,0,-1)),(-6,(1,0,0,1,0,0)),(-1,(1,0,1,0,-1,-1))]
def typedRow873 : LPoly := [(-2,(1,0,1,0,0,0)),(4,(1,0,1,1,-1,-1)),(1,(1,0,1,1,0,-1)),(-1,(1,0,1,1,0,0)),(-2,(1,1,0,0,0,0)),(1,(1,1,0,1,0,-1)),(-1,(1,1,0,1,0,0)),(-2,(1,1,1,0,0,0)),(1,(1,1,1,1,0,-1)),(-1,(1,1,1,1,0,0))]
def typedRow874 : LPoly := ((typedRow869++typedRow870)++(typedRow871++(typedRow872++typedRow873)))
def SixDet16RootSum2Val : UPoly := [(2,typedRow846),(3,typedRow847),(4,typedRow848),(5,typedRow849),(6,typedRow850),(7,typedRow853),(8,typedRow857),(9,typedRow862),(10,typedRow868),(11,typedRow874)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16RootSum2Eq : addUP SixDet16RootTerm2Val [] = SixDet16RootSum2Val := by decide +kernel

def typedRow875 : LPoly := [(-2,(0,0,0,0,0,0))]
def typedRow876 : LPoly := [(1,(0,0,0,-1,0,1)),(-46,(0,0,0,0,0,0)),(1,(0,0,0,1,0,-1))]
def typedRow877 : LPoly := [(19,(0,0,0,-1,0,1)),(-438,(0,0,0,0,0,0)),(19,(0,0,0,1,0,-1))]
def typedRow878 : LPoly := [(1,(-1,0,0,-1,1,1)),(-2,(-1,0,0,0,0,0)),(-1,(-1,0,0,0,1,0)),(-2,(0,-1,0,0,0,0)),(-2,(0,0,-1,0,0,0)),(-1,(0,0,0,-1,0,0)),(144,(0,0,0,-1,0,1)),(1,(0,0,0,0,0,-1)),(-2245,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(144,(0,0,0,1,0,-1)),(-1,(0,0,0,1,0,0)),(-2,(0,0,1,0,0,0)),(-2,(0,1,0,0,0,0)),(-1,(1,0,0,0,-1,0)),(-2,(1,0,0,0,0,0)),(1,(1,0,0,1,-1,-1))]
def typedRow879 : LPoly := [(1,(-1,0,0,-1,0,1)),(13,(-1,0,0,-1,1,1)),(-26,(-1,0,0,0,0,0)),(-13,(-1,0,0,0,1,0)),(-1,(-1,0,0,0,1,1)),(1,(-1,0,0,1,0,-1)),(1,(0,-1,0,-1,0,1)),(-24,(0,-1,0,0,0,0)),(1,(0,-1,0,1,0,-1)),(1,(0,0,-1,-1,0,1)),(-30,(0,0,-1,0,0,0)),(1,(0,0,-1,1,0,-1)),(-14,(0,0,0,-1,0,0)),(560,(0,0,0,-1,0,1)),(14,(0,0,0,0,0,-1)),(-6743,(0,0,0,0,0,0)),(14,(0,0,0,0,0,1)),(560,(0,0,0,1,0,-1)),(-14,(0,0,0,1,0,0)),(1,(0,0,1,-1,0,1))]
def typedRow880 : LPoly := [(-30,(0,0,1,0,0,0)),(1,(0,0,1,1,0,-1)),(1,(0,1,0,-1,0,1)),(-24,(0,1,0,0,0,0)),(1,(0,1,0,1,0,-1)),(1,(1,0,0,-1,0,1)),(-1,(1,0,0,0,-1,-1)),(-13,(1,0,0,0,-1,0)),(-26,(1,0,0,0,0,0)),(13,(1,0,0,1,-1,-1)),(1,(1,0,0,1,0,-1))]
def typedRow881 : LPoly := (typedRow879++typedRow880)
def typedRow882 : LPoly := [(-2,(-1,-1,0,0,0,0)),(-1,(-1,0,0,-1,0,0)),(10,(-1,0,0,-1,0,1)),(64,(-1,0,0,-1,1,1)),(1,(-1,0,0,0,0,-1)),(-126,(-1,0,0,0,0,0)),(-64,(-1,0,0,0,1,0)),(-10,(-1,0,0,0,1,1)),(10,(-1,0,0,1,0,-1)),(1,(-1,1,0,-1,1,1)),(-1,(-1,1,0,0,1,0)),(-2,(0,-1,-1,0,0,0)),(8,(0,-1,0,-1,0,1)),(-107,(0,-1,0,0,0,0)),(8,(0,-1,0,1,0,-1)),(11,(0,0,-1,-1,0,1)),(-168,(0,0,-1,0,0,0)),(11,(0,0,-1,1,0,-1)),(-72,(0,0,0,-1,0,0)),(1198,(0,0,0,-1,0,1))]
def typedRow883 : LPoly := [(1,(0,0,0,-1,1,1)),(1,(0,0,0,0,-1,-1)),(-1,(0,0,0,0,-1,0)),(72,(0,0,0,0,0,-1)),(-12110,(0,0,0,0,0,0)),(72,(0,0,0,0,0,1)),(-1,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(1,(0,0,0,1,-1,-1)),(1198,(0,0,0,1,0,-1)),(-72,(0,0,0,1,0,0)),(11,(0,0,1,-1,0,1)),(-168,(0,0,1,0,0,0)),(11,(0,0,1,1,0,-1)),(8,(0,1,0,-1,0,1)),(-107,(0,1,0,0,0,0)),(8,(0,1,0,1,0,-1)),(-2,(0,1,1,0,0,0)),(-1,(1,-1,0,0,-1,0)),(1,(1,-1,0,1,-1,-1))]
def typedRow884 : LPoly := [(10,(1,0,0,-1,0,1)),(-10,(1,0,0,0,-1,-1)),(-64,(1,0,0,0,-1,0)),(-126,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1)),(64,(1,0,0,1,-1,-1)),(10,(1,0,0,1,0,-1)),(-1,(1,0,0,1,0,0)),(-2,(1,1,0,0,0,0))]
def typedRow885 : LPoly := (typedRow882++(typedRow883++typedRow884))
def typedRow886 : LPoly := [(1,(-1,-1,0,-1,0,1)),(-14,(-1,-1,0,0,0,0)),(1,(-1,-1,0,1,0,-1)),(1,(-1,0,-1,-1,1,1)),(-2,(-1,0,-1,0,0,0)),(-1,(-1,0,-1,0,1,0)),(-9,(-1,0,0,-1,0,0)),(34,(-1,0,0,-1,0,1)),(149,(-1,0,0,-1,1,1)),(9,(-1,0,0,0,0,-1)),(-285,(-1,0,0,0,0,0)),(-149,(-1,0,0,0,1,0)),(-34,(-1,0,0,0,1,1)),(34,(-1,0,0,1,0,-1)),(1,(-1,0,1,-1,1,1)),(-2,(-1,0,1,0,0,0)),(-1,(-1,0,1,0,1,0)),(7,(-1,1,0,-1,1,1)),(-7,(-1,1,0,0,1,0)),(-1,(-1,1,0,0,1,1))]
def typedRow887 : LPoly := [(1,(0,-1,-1,-1,0,1)),(-18,(0,-1,-1,0,0,0)),(1,(0,-1,-1,1,0,-1)),(-1,(0,-1,0,-1,0,0)),(21,(0,-1,0,-1,0,1)),(-1,(0,-1,0,0,-1,-1)),(1,(0,-1,0,0,-1,0)),(1,(0,-1,0,0,0,-1)),(-221,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(-1,(0,-1,0,1,-1,-1)),(21,(0,-1,0,1,0,-1)),(-1,(0,-1,0,1,0,0)),(-1,(0,0,-1,-1,0,0)),(41,(0,0,-1,-1,0,1)),(1,(0,0,-1,0,0,-1)),(-440,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(41,(0,0,-1,1,0,-1)),(-1,(0,0,-1,1,0,0))]
def typedRow888 : LPoly := [(-169,(0,0,0,-1,0,0)),(1407,(0,0,0,-1,0,1)),(8,(0,0,0,-1,1,1)),(8,(0,0,0,0,-1,-1)),(-8,(0,0,0,0,-1,0)),(169,(0,0,0,0,0,-1)),(-12734,(0,0,0,0,0,0)),(169,(0,0,0,0,0,1)),(-8,(0,0,0,0,1,0)),(8,(0,0,0,0,1,1)),(8,(0,0,0,1,-1,-1)),(1407,(0,0,0,1,0,-1)),(-169,(0,0,0,1,0,0)),(-1,(0,0,1,-1,0,0)),(41,(0,0,1,-1,0,1)),(1,(0,0,1,0,0,-1)),(-440,(0,0,1,0,0,0)),(1,(0,0,1,0,0,1)),(41,(0,0,1,1,0,-1)),(-1,(0,0,1,1,0,0))]
def typedRow889 : LPoly := [(-1,(0,1,0,-1,0,0)),(21,(0,1,0,-1,0,1)),(-1,(0,1,0,-1,1,1)),(1,(0,1,0,0,0,-1)),(-221,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(1,(0,1,0,0,1,0)),(-1,(0,1,0,0,1,1)),(21,(0,1,0,1,0,-1)),(-1,(0,1,0,1,0,0)),(1,(0,1,1,-1,0,1)),(-18,(0,1,1,0,0,0)),(1,(0,1,1,1,0,-1)),(-1,(1,-1,0,0,-1,-1)),(-7,(1,-1,0,0,-1,0)),(7,(1,-1,0,1,-1,-1)),(-1,(1,0,-1,0,-1,0)),(-2,(1,0,-1,0,0,0)),(1,(1,0,-1,1,-1,-1)),(34,(1,0,0,-1,0,1))]
def typedRow890 : LPoly := [(-34,(1,0,0,0,-1,-1)),(-149,(1,0,0,0,-1,0)),(-285,(1,0,0,0,0,0)),(9,(1,0,0,0,0,1)),(149,(1,0,0,1,-1,-1)),(34,(1,0,0,1,0,-1)),(-9,(1,0,0,1,0,0)),(-1,(1,0,1,0,-1,0)),(-2,(1,0,1,0,0,0)),(1,(1,0,1,1,-1,-1)),(1,(1,1,0,-1,0,1)),(-14,(1,1,0,0,0,0)),(1,(1,1,0,1,0,-1))]
def typedRow891 : LPoly := ((typedRow886++typedRow887)++(typedRow888++(typedRow889++typedRow890)))
def typedRow892 : LPoly := [(-2,(-1,-1,-1,0,0,0)),(-1,(-1,-1,0,-1,0,0)),(4,(-1,-1,0,-1,0,1)),(1,(-1,-1,0,0,0,-1)),(-31,(-1,-1,0,0,0,0)),(4,(-1,-1,0,1,0,-1)),(1,(-1,0,-1,-1,0,1)),(6,(-1,0,-1,-1,1,1)),(-10,(-1,0,-1,0,0,0)),(-6,(-1,0,-1,0,1,0)),(-1,(-1,0,-1,0,1,1)),(1,(-1,0,-1,1,0,-1)),(-25,(-1,0,0,-1,0,0)),(49,(-1,0,0,-1,0,1)),(166,(-1,0,0,-1,1,1)),(25,(-1,0,0,0,0,-1)),(-309,(-1,0,0,0,0,0)),(-166,(-1,0,0,0,1,0)),(-46,(-1,0,0,0,1,1)),(49,(-1,0,0,1,0,-1))]
def typedRow893 : LPoly := [(1,(-1,0,1,-1,0,1)),(6,(-1,0,1,-1,1,1)),(-10,(-1,0,1,0,0,0)),(-6,(-1,0,1,0,1,0)),(-1,(-1,0,1,0,1,1)),(1,(-1,0,1,1,0,-1)),(16,(-1,1,0,-1,1,1)),(-16,(-1,1,0,0,1,0)),(-4,(-1,1,0,0,1,1)),(1,(-1,1,1,-1,1,1)),(-1,(-1,1,1,0,1,0)),(5,(0,-1,-1,-1,0,1)),(-51,(0,-1,-1,0,0,0)),(5,(0,-1,-1,1,0,-1)),(-4,(0,-1,0,-1,0,0)),(21,(0,-1,0,-1,0,1)),(-5,(0,-1,0,0,-1,-1)),(4,(0,-1,0,0,-1,0)),(4,(0,-1,0,0,0,-1)),(-216,(0,-1,0,0,0,0))]
def typedRow894 : LPoly := [(4,(0,-1,0,0,0,1)),(-4,(0,-1,0,1,-1,-1)),(21,(0,-1,0,1,0,-1)),(-4,(0,-1,0,1,0,0)),(-6,(0,0,-1,-1,0,0)),(62,(0,0,-1,-1,0,1)),(6,(0,0,-1,0,0,-1)),(-552,(0,0,-1,0,0,0)),(6,(0,0,-1,0,0,1)),(62,(0,0,-1,1,0,-1)),(-6,(0,0,-1,1,0,0)),(-182,(0,0,0,-1,0,0)),(859,(0,0,0,-1,0,1)),(20,(0,0,0,-1,1,1)),(20,(0,0,0,0,-1,-1)),(-20,(0,0,0,0,-1,0)),(182,(0,0,0,0,0,-1)),(-7366,(0,0,0,0,0,0)),(182,(0,0,0,0,0,1)),(-20,(0,0,0,0,1,0))]
def typedRow895 : LPoly := [(20,(0,0,0,0,1,1)),(20,(0,0,0,1,-1,-1)),(859,(0,0,0,1,0,-1)),(-182,(0,0,0,1,0,0)),(-6,(0,0,1,-1,0,0)),(62,(0,0,1,-1,0,1)),(6,(0,0,1,0,0,-1)),(-552,(0,0,1,0,0,0)),(6,(0,0,1,0,0,1)),(62,(0,0,1,1,0,-1)),(-6,(0,0,1,1,0,0)),(-4,(0,1,0,-1,0,0)),(21,(0,1,0,-1,0,1)),(-4,(0,1,0,-1,1,1)),(4,(0,1,0,0,0,-1)),(-216,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(4,(0,1,0,0,1,0)),(-5,(0,1,0,0,1,1)),(21,(0,1,0,1,0,-1))]
def typedRow896 : LPoly := [(-4,(0,1,0,1,0,0)),(5,(0,1,1,-1,0,1)),(-51,(0,1,1,0,0,0)),(5,(0,1,1,1,0,-1)),(-1,(1,-1,-1,0,-1,0)),(1,(1,-1,-1,1,-1,-1)),(-4,(1,-1,0,0,-1,-1)),(-16,(1,-1,0,0,-1,0)),(16,(1,-1,0,1,-1,-1)),(1,(1,0,-1,-1,0,1)),(-1,(1,0,-1,0,-1,-1)),(-6,(1,0,-1,0,-1,0)),(-10,(1,0,-1,0,0,0)),(6,(1,0,-1,1,-1,-1)),(1,(1,0,-1,1,0,-1)),(49,(1,0,0,-1,0,1)),(-46,(1,0,0,0,-1,-1)),(-166,(1,0,0,0,-1,0)),(-309,(1,0,0,0,0,0)),(25,(1,0,0,0,0,1))]
def typedRow897 : LPoly := [(166,(1,0,0,1,-1,-1)),(49,(1,0,0,1,0,-1)),(-25,(1,0,0,1,0,0)),(1,(1,0,1,-1,0,1)),(-1,(1,0,1,0,-1,-1)),(-6,(1,0,1,0,-1,0)),(-10,(1,0,1,0,0,0)),(6,(1,0,1,1,-1,-1)),(1,(1,0,1,1,0,-1)),(4,(1,1,0,-1,0,1)),(-31,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(4,(1,1,0,1,0,-1)),(-1,(1,1,0,1,0,0)),(-2,(1,1,1,0,0,0))]
def typedRow898 : LPoly := ((typedRow892++(typedRow893++typedRow894))++(typedRow895++(typedRow896++typedRow897)))
def typedRow899 : LPoly := [(1,(-1,-1,-1,-1,0,1)),(-8,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,1,0,-1)),(-3,(-1,-1,0,-1,0,0)),(4,(-1,-1,0,-1,0,1)),(3,(-1,-1,0,0,0,-1)),(-23,(-1,-1,0,0,0,0)),(4,(-1,-1,0,1,0,-1)),(-1,(-1,0,-1,-1,0,0)),(2,(-1,0,-1,-1,0,1)),(10,(-1,0,-1,-1,1,1)),(1,(-1,0,-1,0,0,-1)),(-12,(-1,0,-1,0,0,0)),(-10,(-1,0,-1,0,1,0)),(-3,(-1,0,-1,0,1,1)),(2,(-1,0,-1,1,0,-1)),(-24,(-1,0,0,-1,0,0)),(30,(-1,0,0,-1,0,1)),(78,(-1,0,0,-1,1,1)),(24,(-1,0,0,0,0,-1))]
def typedRow900 : LPoly := [(-150,(-1,0,0,0,0,0)),(-78,(-1,0,0,0,1,0)),(-21,(-1,0,0,0,1,1)),(30,(-1,0,0,1,0,-1)),(-1,(-1,0,1,-1,0,0)),(2,(-1,0,1,-1,0,1)),(10,(-1,0,1,-1,1,1)),(1,(-1,0,1,0,0,-1)),(-12,(-1,0,1,0,0,0)),(-10,(-1,0,1,0,1,0)),(-3,(-1,0,1,0,1,1)),(2,(-1,0,1,1,0,-1)),(13,(-1,1,0,-1,1,1)),(-13,(-1,1,0,0,1,0)),(-4,(-1,1,0,0,1,1)),(4,(-1,1,1,-1,1,1)),(-4,(-1,1,1,0,1,0)),(-1,(-1,1,1,0,1,1)),(-1,(0,-1,-1,-1,0,0)),(5,(0,-1,-1,-1,0,1))]
def typedRow901 : LPoly := [(-1,(0,-1,-1,0,-1,-1)),(1,(0,-1,-1,0,-1,0)),(1,(0,-1,-1,0,0,-1)),(-50,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1)),(-1,(0,-1,-1,1,-1,-1)),(5,(0,-1,-1,1,0,-1)),(-1,(0,-1,-1,1,0,0)),(-4,(0,-1,0,-1,0,0)),(8,(0,-1,0,-1,0,1)),(-7,(0,-1,0,0,-1,-1)),(4,(0,-1,0,0,-1,0)),(4,(0,-1,0,0,0,-1)),(-95,(0,-1,0,0,0,0)),(4,(0,-1,0,0,0,1)),(-4,(0,-1,0,1,-1,-1)),(8,(0,-1,0,1,0,-1)),(-4,(0,-1,0,1,0,0)),(-9,(0,0,-1,-1,0,0)),(37,(0,0,-1,-1,0,1))]
def typedRow902 : LPoly := [(1,(0,0,-1,-1,1,1)),(1,(0,0,-1,0,-1,-1)),(-1,(0,0,-1,0,-1,0)),(9,(0,0,-1,0,0,-1)),(-307,(0,0,-1,0,0,0)),(9,(0,0,-1,0,0,1)),(-1,(0,0,-1,0,1,0)),(1,(0,0,-1,0,1,1)),(1,(0,0,-1,1,-1,-1)),(37,(0,0,-1,1,0,-1)),(-9,(0,0,-1,1,0,0)),(-79,(0,0,0,-1,0,0)),(240,(0,0,0,-1,0,1)),(18,(0,0,0,-1,1,1)),(18,(0,0,0,0,-1,-1)),(-18,(0,0,0,0,-1,0)),(79,(0,0,0,0,0,-1)),(-2059,(0,0,0,0,0,0)),(79,(0,0,0,0,0,1)),(-18,(0,0,0,0,1,0))]
def typedRow903 : LPoly := [(18,(0,0,0,0,1,1)),(18,(0,0,0,1,-1,-1)),(240,(0,0,0,1,0,-1)),(-79,(0,0,0,1,0,0)),(-9,(0,0,1,-1,0,0)),(37,(0,0,1,-1,0,1)),(1,(0,0,1,-1,1,1)),(1,(0,0,1,0,-1,-1)),(-1,(0,0,1,0,-1,0)),(9,(0,0,1,0,0,-1)),(-307,(0,0,1,0,0,0)),(9,(0,0,1,0,0,1)),(-1,(0,0,1,0,1,0)),(1,(0,0,1,0,1,1)),(1,(0,0,1,1,-1,-1)),(37,(0,0,1,1,0,-1)),(-9,(0,0,1,1,0,0)),(-4,(0,1,0,-1,0,0)),(8,(0,1,0,-1,0,1)),(-4,(0,1,0,-1,1,1))]
def typedRow904 : LPoly := [(4,(0,1,0,0,0,-1)),(-95,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(4,(0,1,0,0,1,0)),(-7,(0,1,0,0,1,1)),(8,(0,1,0,1,0,-1)),(-4,(0,1,0,1,0,0)),(-1,(0,1,1,-1,0,0)),(5,(0,1,1,-1,0,1)),(-1,(0,1,1,-1,1,1)),(1,(0,1,1,0,0,-1)),(-50,(0,1,1,0,0,0)),(1,(0,1,1,0,0,1)),(1,(0,1,1,0,1,0)),(-1,(0,1,1,0,1,1)),(5,(0,1,1,1,0,-1)),(-1,(0,1,1,1,0,0)),(-1,(1,-1,-1,0,-1,-1)),(-4,(1,-1,-1,0,-1,0)),(4,(1,-1,-1,1,-1,-1))]
def typedRow905 : LPoly := [(-4,(1,-1,0,0,-1,-1)),(-13,(1,-1,0,0,-1,0)),(13,(1,-1,0,1,-1,-1)),(2,(1,0,-1,-1,0,1)),(-3,(1,0,-1,0,-1,-1)),(-10,(1,0,-1,0,-1,0)),(-12,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(10,(1,0,-1,1,-1,-1)),(2,(1,0,-1,1,0,-1)),(-1,(1,0,-1,1,0,0)),(30,(1,0,0,-1,0,1)),(-21,(1,0,0,0,-1,-1)),(-78,(1,0,0,0,-1,0)),(-150,(1,0,0,0,0,0)),(24,(1,0,0,0,0,1)),(78,(1,0,0,1,-1,-1)),(30,(1,0,0,1,0,-1)),(-24,(1,0,0,1,0,0)),(2,(1,0,1,-1,0,1))]
def typedRow906 : LPoly := [(-3,(1,0,1,0,-1,-1)),(-10,(1,0,1,0,-1,0)),(-12,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(10,(1,0,1,1,-1,-1)),(2,(1,0,1,1,0,-1)),(-1,(1,0,1,1,0,0)),(4,(1,1,0,-1,0,1)),(-23,(1,1,0,0,0,0)),(3,(1,1,0,0,0,1)),(4,(1,1,0,1,0,-1)),(-3,(1,1,0,1,0,0)),(1,(1,1,1,-1,0,1)),(-8,(1,1,1,0,0,0)),(1,(1,1,1,1,0,-1))]
def typedRow907 : LPoly := (((typedRow899++typedRow900)++(typedRow901++typedRow902))++((typedRow903++typedRow904)++(typedRow905++typedRow906)))
def typedRow908 : LPoly := [(-1,(-1,-1,-1,-1,0,0)),(1,(-1,-1,-1,-1,0,1)),(1,(-1,-1,-1,0,0,-1)),(-5,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,1,0,-1)),(-1,(-1,-1,0,-1,0,0)),(1,(-1,-1,0,-1,0,1)),(1,(-1,-1,0,0,0,-1)),(-5,(-1,-1,0,0,0,0)),(1,(-1,-1,0,1,0,-1)),(-1,(-1,0,-1,-1,0,0)),(1,(-1,0,-1,-1,0,1)),(4,(-1,0,-1,-1,1,1)),(1,(-1,0,-1,0,0,-1)),(-4,(-1,0,-1,0,0,0)),(-4,(-1,0,-1,0,1,0)),(-1,(-1,0,-1,0,1,1)),(1,(-1,0,-1,1,0,-1)),(-6,(-1,0,0,-1,0,0)),(6,(-1,0,0,-1,0,1))]
def typedRow909 : LPoly := [(11,(-1,0,0,-1,1,1)),(6,(-1,0,0,0,0,-1)),(-25,(-1,0,0,0,0,0)),(-11,(-1,0,0,0,1,0)),(-2,(-1,0,0,0,1,1)),(6,(-1,0,0,1,0,-1)),(-1,(-1,0,1,-1,0,0)),(1,(-1,0,1,-1,0,1)),(4,(-1,0,1,-1,1,1)),(1,(-1,0,1,0,0,-1)),(-4,(-1,0,1,0,0,0)),(-4,(-1,0,1,0,1,0)),(-1,(-1,0,1,0,1,1)),(1,(-1,0,1,1,0,-1)),(3,(-1,1,0,-1,1,1)),(-3,(-1,1,0,0,1,0)),(-1,(-1,1,0,0,1,1)),(3,(-1,1,1,-1,1,1)),(-3,(-1,1,1,0,1,0)),(-1,(-1,1,1,0,1,1))]
def typedRow910 : LPoly := [(-1,(0,-1,-1,-1,0,0)),(1,(0,-1,-1,-1,0,1)),(-2,(0,-1,-1,0,-1,-1)),(1,(0,-1,-1,0,-1,0)),(1,(0,-1,-1,0,0,-1)),(-15,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1)),(-1,(0,-1,-1,1,-1,-1)),(1,(0,-1,-1,1,0,-1)),(-1,(0,-1,-1,1,0,0)),(-1,(0,-1,0,-1,0,0)),(1,(0,-1,0,-1,0,1)),(-2,(0,-1,0,0,-1,-1)),(1,(0,-1,0,0,-1,0)),(1,(0,-1,0,0,0,-1)),(-15,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(-1,(0,-1,0,1,-1,-1)),(1,(0,-1,0,1,0,-1)),(-1,(0,-1,0,1,0,0))]
def typedRow911 : LPoly := [(-3,(0,0,-1,-1,0,0)),(7,(0,0,-1,-1,0,1)),(1,(0,0,-1,-1,1,1)),(1,(0,0,-1,0,-1,-1)),(-1,(0,0,-1,0,-1,0)),(3,(0,0,-1,0,0,-1)),(-59,(0,0,-1,0,0,0)),(3,(0,0,-1,0,0,1)),(-1,(0,0,-1,0,1,0)),(1,(0,0,-1,0,1,1)),(1,(0,0,-1,1,-1,-1)),(7,(0,0,-1,1,0,-1)),(-3,(0,0,-1,1,0,0)),(-10,(0,0,0,-1,0,0)),(22,(0,0,0,-1,0,1)),(5,(0,0,0,-1,1,1)),(5,(0,0,0,0,-1,-1)),(-5,(0,0,0,0,-1,0)),(10,(0,0,0,0,0,-1)),(-201,(0,0,0,0,0,0))]
def typedRow912 : LPoly := [(10,(0,0,0,0,0,1)),(-5,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(5,(0,0,0,1,-1,-1)),(22,(0,0,0,1,0,-1)),(-10,(0,0,0,1,0,0)),(-3,(0,0,1,-1,0,0)),(7,(0,0,1,-1,0,1)),(1,(0,0,1,-1,1,1)),(1,(0,0,1,0,-1,-1)),(-1,(0,0,1,0,-1,0)),(3,(0,0,1,0,0,-1)),(-59,(0,0,1,0,0,0)),(3,(0,0,1,0,0,1)),(-1,(0,0,1,0,1,0)),(1,(0,0,1,0,1,1)),(1,(0,0,1,1,-1,-1)),(7,(0,0,1,1,0,-1)),(-3,(0,0,1,1,0,0)),(-1,(0,1,0,-1,0,0))]
def typedRow913 : LPoly := [(1,(0,1,0,-1,0,1)),(-1,(0,1,0,-1,1,1)),(1,(0,1,0,0,0,-1)),(-15,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(1,(0,1,0,0,1,0)),(-2,(0,1,0,0,1,1)),(1,(0,1,0,1,0,-1)),(-1,(0,1,0,1,0,0)),(-1,(0,1,1,-1,0,0)),(1,(0,1,1,-1,0,1)),(-1,(0,1,1,-1,1,1)),(1,(0,1,1,0,0,-1)),(-15,(0,1,1,0,0,0)),(1,(0,1,1,0,0,1)),(1,(0,1,1,0,1,0)),(-2,(0,1,1,0,1,1)),(1,(0,1,1,1,0,-1)),(-1,(0,1,1,1,0,0)),(-1,(1,-1,-1,0,-1,-1))]
def typedRow914 : LPoly := [(-3,(1,-1,-1,0,-1,0)),(3,(1,-1,-1,1,-1,-1)),(-1,(1,-1,0,0,-1,-1)),(-3,(1,-1,0,0,-1,0)),(3,(1,-1,0,1,-1,-1)),(1,(1,0,-1,-1,0,1)),(-1,(1,0,-1,0,-1,-1)),(-4,(1,0,-1,0,-1,0)),(-4,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(4,(1,0,-1,1,-1,-1)),(1,(1,0,-1,1,0,-1)),(-1,(1,0,-1,1,0,0)),(6,(1,0,0,-1,0,1)),(-2,(1,0,0,0,-1,-1)),(-11,(1,0,0,0,-1,0)),(-25,(1,0,0,0,0,0)),(6,(1,0,0,0,0,1)),(11,(1,0,0,1,-1,-1)),(6,(1,0,0,1,0,-1))]
def typedRow915 : LPoly := [(-6,(1,0,0,1,0,0)),(1,(1,0,1,-1,0,1)),(-1,(1,0,1,0,-1,-1)),(-4,(1,0,1,0,-1,0)),(-4,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(4,(1,0,1,1,-1,-1)),(1,(1,0,1,1,0,-1)),(-1,(1,0,1,1,0,0)),(1,(1,1,0,-1,0,1)),(-5,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(1,(1,1,0,1,0,-1)),(-1,(1,1,0,1,0,0)),(1,(1,1,1,-1,0,1)),(-5,(1,1,1,0,0,0)),(1,(1,1,1,0,0,1)),(1,(1,1,1,1,0,-1)),(-1,(1,1,1,1,0,0))]
def typedRow916 : LPoly := (((typedRow908++typedRow909)++(typedRow910++typedRow911))++((typedRow912++typedRow913)++(typedRow914++typedRow915)))
def SixDet16RootSum1Val : UPoly := [(2,typedRow875),(3,typedRow876),(4,typedRow877),(5,typedRow878),(6,typedRow881),(7,typedRow885),(8,typedRow891),(9,typedRow898),(10,typedRow907),(11,typedRow916)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16RootSum1Eq : addUP SixDet16RootTerm1Val SixDet16RootSum2Val = SixDet16RootSum1Val := by decide +kernel

def typedRow917 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow918 : LPoly := [(28,(0,0,0,0,0,0))]
def typedRow919 : LPoly := [(335,(0,0,0,0,0,0))]
def typedRow920 : LPoly := [(1,(-1,0,0,0,0,0)),(1,(-1,0,0,0,1,0)),(1,(0,-1,0,0,0,0)),(1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,0)),(1,(0,0,0,-1,0,1)),(2245,(0,0,0,0,0,0)),(1,(0,0,0,1,0,-1)),(1,(0,0,0,1,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,0)),(1,(1,0,0,0,-1,0)),(1,(1,0,0,0,0,0))]
def typedRow921 : LPoly := [(18,(-1,0,0,0,0,0)),(17,(-1,0,0,0,1,0)),(17,(0,-1,0,0,0,0)),(20,(0,0,-1,0,0,0)),(18,(0,0,0,-1,0,0)),(19,(0,0,0,-1,0,1)),(9281,(0,0,0,0,0,0)),(19,(0,0,0,1,0,-1)),(18,(0,0,0,1,0,0)),(20,(0,0,1,0,0,0)),(17,(0,1,0,0,0,0)),(17,(1,0,0,0,-1,0)),(18,(1,0,0,0,0,0))]
def typedRow922 : LPoly := [(1,(-1,-1,0,0,0,0)),(1,(-1,0,0,-1,0,0)),(1,(-1,0,0,-1,1,1)),(130,(-1,0,0,0,0,0)),(118,(-1,0,0,0,1,0)),(1,(-1,0,0,1,1,0)),(1,(-1,1,0,0,1,0)),(1,(0,-1,-1,0,0,0)),(115,(0,-1,0,0,0,0)),(160,(0,0,-1,0,0,0)),(130,(0,0,0,-1,0,0)),(144,(0,0,0,-1,0,1)),(1,(0,0,0,0,-1,0)),(1,(0,0,0,0,0,-1)),(24570,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(1,(0,0,0,0,1,0)),(144,(0,0,0,1,0,-1)),(130,(0,0,0,1,0,0)),(160,(0,0,1,0,0,0))]
def typedRow923 : LPoly := [(115,(0,1,0,0,0,0)),(1,(0,1,1,0,0,0)),(1,(1,-1,0,0,-1,0)),(1,(1,0,0,-1,-1,0)),(118,(1,0,0,0,-1,0)),(130,(1,0,0,0,0,0)),(1,(1,0,0,1,-1,-1)),(1,(1,0,0,1,0,0)),(1,(1,1,0,0,0,0))]
def typedRow924 : LPoly := (typedRow922++typedRow923)
def typedRow925 : LPoly := [(12,(-1,-1,0,0,0,0)),(1,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,1,0)),(13,(-1,0,0,-1,0,0)),(1,(-1,0,0,-1,0,1)),(13,(-1,0,0,-1,1,1)),(484,(-1,0,0,0,0,0)),(431,(-1,0,0,0,1,0)),(-1,(-1,0,0,0,1,1)),(1,(-1,0,0,1,0,-1)),(12,(-1,0,0,1,1,0)),(1,(-1,0,1,0,0,0)),(1,(-1,0,1,0,1,0)),(11,(-1,1,0,0,1,0)),(14,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,0,0)),(1,(0,-1,0,-1,0,1)),(-1,(0,-1,0,0,-1,0)),(399,(0,-1,0,0,0,0)),(1,(0,-1,0,1,0,-1))]
def typedRow926 : LPoly := [(1,(0,-1,0,1,0,0)),(1,(0,0,-1,-1,0,0)),(1,(0,0,-1,-1,0,1)),(659,(0,0,-1,0,0,0)),(1,(0,0,-1,1,0,-1)),(1,(0,0,-1,1,0,0)),(-1,(0,0,0,-1,-1,0)),(486,(0,0,0,-1,0,0)),(560,(0,0,0,-1,0,1)),(12,(0,0,0,0,-1,0)),(14,(0,0,0,0,0,-1)),(41869,(0,0,0,0,0,0)),(14,(0,0,0,0,0,1)),(12,(0,0,0,0,1,0)),(560,(0,0,0,1,0,-1)),(486,(0,0,0,1,0,0)),(-1,(0,0,0,1,1,0)),(1,(0,0,1,-1,0,0)),(1,(0,0,1,-1,0,1)),(659,(0,0,1,0,0,0))]
def typedRow927 : LPoly := [(1,(0,0,1,1,0,-1)),(1,(0,0,1,1,0,0)),(1,(0,1,0,-1,0,0)),(1,(0,1,0,-1,0,1)),(399,(0,1,0,0,0,0)),(-1,(0,1,0,0,1,0)),(1,(0,1,0,1,0,-1)),(1,(0,1,0,1,0,0)),(14,(0,1,1,0,0,0)),(11,(1,-1,0,0,-1,0)),(1,(1,0,-1,0,-1,0)),(1,(1,0,-1,0,0,0)),(12,(1,0,0,-1,-1,0)),(1,(1,0,0,-1,0,1)),(-1,(1,0,0,0,-1,-1)),(431,(1,0,0,0,-1,0)),(484,(1,0,0,0,0,0)),(13,(1,0,0,1,-1,-1)),(1,(1,0,0,1,0,-1)),(13,(1,0,0,1,0,0))]
def typedRow928 : LPoly := [(1,(1,0,1,0,-1,0)),(1,(1,0,1,0,0,0)),(12,(1,1,0,0,0,0))]
def typedRow929 : LPoly := ((typedRow925++typedRow926)++(typedRow927++typedRow928))
def typedRow930 : LPoly := [(1,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,-1,0,0)),(53,(-1,-1,0,0,0,0)),(10,(-1,0,-1,0,0,0)),(10,(-1,0,-1,0,1,0)),(63,(-1,0,0,-1,0,0)),(10,(-1,0,0,-1,0,1)),(64,(-1,0,0,-1,1,1)),(1,(-1,0,0,0,0,-1)),(995,(-1,0,0,0,0,0)),(889,(-1,0,0,0,1,0)),(-10,(-1,0,0,0,1,1)),(10,(-1,0,0,1,0,-1)),(54,(-1,0,0,1,1,0)),(10,(-1,0,1,0,0,0)),(10,(-1,0,1,0,1,0)),(1,(-1,1,0,-1,1,1)),(46,(-1,1,0,0,1,0)),(1,(-1,1,0,1,1,0)),(1,(-1,1,1,0,1,0))]
def typedRow931 : LPoly := [(72,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,-1,0)),(8,(0,-1,0,-1,0,0)),(8,(0,-1,0,-1,0,1)),(-8,(0,-1,0,0,-1,0)),(762,(0,-1,0,0,0,0)),(8,(0,-1,0,1,0,-1)),(8,(0,-1,0,1,0,0)),(10,(0,0,-1,-1,0,0)),(11,(0,0,-1,-1,0,1)),(1497,(0,0,-1,0,0,0)),(11,(0,0,-1,1,0,-1)),(10,(0,0,-1,1,0,0)),(-9,(0,0,0,-1,-1,0)),(1010,(0,0,0,-1,0,0)),(1198,(0,0,0,-1,0,1)),(1,(0,0,0,-1,1,1)),(1,(0,0,0,0,-1,-1)),(54,(0,0,0,0,-1,0)),(72,(0,0,0,0,0,-1))]
def typedRow932 : LPoly := [(45014,(0,0,0,0,0,0)),(72,(0,0,0,0,0,1)),(54,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(1,(0,0,0,1,-1,-1)),(1198,(0,0,0,1,0,-1)),(1010,(0,0,0,1,0,0)),(-9,(0,0,0,1,1,0)),(10,(0,0,1,-1,0,0)),(11,(0,0,1,-1,0,1)),(1497,(0,0,1,0,0,0)),(11,(0,0,1,1,0,-1)),(10,(0,0,1,1,0,0)),(8,(0,1,0,-1,0,0)),(8,(0,1,0,-1,0,1)),(762,(0,1,0,0,0,0)),(-8,(0,1,0,0,1,0)),(8,(0,1,0,1,0,-1)),(8,(0,1,0,1,0,0)),(1,(0,1,0,1,1,0))]
def typedRow933 : LPoly := [(72,(0,1,1,0,0,0)),(1,(1,-1,-1,0,-1,0)),(1,(1,-1,0,-1,-1,0)),(46,(1,-1,0,0,-1,0)),(1,(1,-1,0,1,-1,-1)),(10,(1,0,-1,0,-1,0)),(10,(1,0,-1,0,0,0)),(54,(1,0,0,-1,-1,0)),(10,(1,0,0,-1,0,1)),(-10,(1,0,0,0,-1,-1)),(889,(1,0,0,0,-1,0)),(995,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1)),(64,(1,0,0,1,-1,-1)),(10,(1,0,0,1,0,-1)),(63,(1,0,0,1,0,0)),(10,(1,0,1,0,-1,0)),(10,(1,0,1,0,0,0)),(53,(1,1,0,0,0,0)),(1,(1,1,0,1,0,0))]
def typedRow934 : LPoly := [(1,(1,1,1,0,0,0))]
def typedRow935 : LPoly := ((typedRow930++typedRow931)++(typedRow932++(typedRow933++typedRow934)))
def typedRow936 : LPoly := [(9,(-1,-1,-1,0,0,0)),(7,(-1,-1,0,-1,0,0)),(1,(-1,-1,0,-1,0,1)),(107,(-1,-1,0,0,0,0)),(1,(-1,-1,0,1,0,-1)),(1,(-1,0,-1,-1,0,0)),(1,(-1,0,-1,-1,1,1)),(33,(-1,0,-1,0,0,0)),(36,(-1,0,-1,0,1,0)),(1,(-1,0,-1,1,1,0)),(142,(-1,0,0,-1,0,0)),(34,(-1,0,0,-1,0,1)),(149,(-1,0,0,-1,1,1)),(9,(-1,0,0,0,0,-1)),(1125,(-1,0,0,0,0,0)),(1031,(-1,0,0,0,1,0)),(-34,(-1,0,0,0,1,1)),(34,(-1,0,0,1,0,-1)),(114,(-1,0,0,1,1,0)),(1,(-1,0,1,-1,0,0))]
def typedRow937 : LPoly := [(1,(-1,0,1,-1,1,1)),(33,(-1,0,1,0,0,0)),(36,(-1,0,1,0,1,0)),(1,(-1,0,1,1,1,0)),(7,(-1,1,0,-1,1,1)),(91,(-1,1,0,0,1,0)),(-1,(-1,1,0,0,1,1)),(6,(-1,1,0,1,1,0)),(8,(-1,1,1,0,1,0)),(1,(0,-1,-1,-1,0,0)),(1,(0,-1,-1,-1,0,1)),(-1,(0,-1,-1,0,-1,0)),(169,(0,-1,-1,0,0,0)),(1,(0,-1,-1,1,0,-1)),(1,(0,-1,-1,1,0,0)),(6,(0,-1,0,-1,-1,0)),(23,(0,-1,0,-1,0,0)),(21,(0,-1,0,-1,0,1)),(-1,(0,-1,0,0,-1,-1)),(-22,(0,-1,0,0,-1,0))]
def typedRow938 : LPoly := [(1,(0,-1,0,0,0,-1)),(801,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(-1,(0,-1,0,1,-1,-1)),(21,(0,-1,0,1,0,-1)),(23,(0,-1,0,1,0,0)),(35,(0,0,-1,-1,0,0)),(41,(0,0,-1,-1,0,1)),(1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,0,-1)),(1865,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(1,(0,0,-1,0,1,0)),(41,(0,0,-1,1,0,-1)),(35,(0,0,-1,1,0,0)),(-27,(0,0,0,-1,-1,0)),(1164,(0,0,0,-1,0,0)),(1407,(0,0,0,-1,0,1)),(8,(0,0,0,-1,1,1)),(8,(0,0,0,0,-1,-1))]
def typedRow939 : LPoly := [(113,(0,0,0,0,-1,0)),(169,(0,0,0,0,0,-1)),(29119,(0,0,0,0,0,0)),(169,(0,0,0,0,0,1)),(113,(0,0,0,0,1,0)),(8,(0,0,0,0,1,1)),(8,(0,0,0,1,-1,-1)),(1407,(0,0,0,1,0,-1)),(1164,(0,0,0,1,0,0)),(-27,(0,0,0,1,1,0)),(35,(0,0,1,-1,0,0)),(41,(0,0,1,-1,0,1)),(1,(0,0,1,0,-1,0)),(1,(0,0,1,0,0,-1)),(1865,(0,0,1,0,0,0)),(1,(0,0,1,0,0,1)),(1,(0,0,1,0,1,0)),(41,(0,0,1,1,0,-1)),(35,(0,0,1,1,0,0)),(23,(0,1,0,-1,0,0))]
def typedRow940 : LPoly := [(21,(0,1,0,-1,0,1)),(-1,(0,1,0,-1,1,1)),(1,(0,1,0,0,0,-1)),(801,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(-22,(0,1,0,0,1,0)),(-1,(0,1,0,0,1,1)),(21,(0,1,0,1,0,-1)),(23,(0,1,0,1,0,0)),(6,(0,1,0,1,1,0)),(1,(0,1,1,-1,0,0)),(1,(0,1,1,-1,0,1)),(169,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0)),(1,(0,1,1,1,0,-1)),(1,(0,1,1,1,0,0)),(8,(1,-1,-1,0,-1,0)),(6,(1,-1,0,-1,-1,0)),(-1,(1,-1,0,0,-1,-1)),(91,(1,-1,0,0,-1,0))]
def typedRow941 : LPoly := [(7,(1,-1,0,1,-1,-1)),(1,(1,0,-1,-1,-1,0)),(36,(1,0,-1,0,-1,0)),(33,(1,0,-1,0,0,0)),(1,(1,0,-1,1,-1,-1)),(1,(1,0,-1,1,0,0)),(114,(1,0,0,-1,-1,0)),(34,(1,0,0,-1,0,1)),(-34,(1,0,0,0,-1,-1)),(1031,(1,0,0,0,-1,0)),(1125,(1,0,0,0,0,0)),(9,(1,0,0,0,0,1)),(149,(1,0,0,1,-1,-1)),(34,(1,0,0,1,0,-1)),(142,(1,0,0,1,0,0)),(1,(1,0,1,-1,-1,0)),(36,(1,0,1,0,-1,0)),(33,(1,0,1,0,0,0)),(1,(1,0,1,1,-1,-1)),(1,(1,0,1,1,0,0))]
def typedRow942 : LPoly := [(1,(1,1,0,-1,0,1)),(107,(1,1,0,0,0,0)),(1,(1,1,0,1,0,-1)),(7,(1,1,0,1,0,0)),(9,(1,1,1,0,0,0))]
def typedRow943 : LPoly := ((typedRow936++(typedRow937++typedRow938))++((typedRow939++typedRow940)++(typedRow941++typedRow942)))
def typedRow944 : LPoly := [(1,(-1,-1,-1,-1,0,0)),(25,(-1,-1,-1,0,0,0)),(16,(-1,-1,0,-1,0,0)),(4,(-1,-1,0,-1,0,1)),(1,(-1,-1,0,0,0,-1)),(99,(-1,-1,0,0,0,0)),(4,(-1,-1,0,1,0,-1)),(5,(-1,0,-1,-1,0,0)),(1,(-1,0,-1,-1,0,1)),(6,(-1,0,-1,-1,1,1)),(42,(-1,0,-1,0,0,0)),(56,(-1,0,-1,0,1,0)),(-1,(-1,0,-1,0,1,1)),(1,(-1,0,-1,1,0,-1)),(5,(-1,0,-1,1,1,0)),(150,(-1,0,0,-1,0,0)),(49,(-1,0,0,-1,0,1)),(166,(-1,0,0,-1,1,1)),(25,(-1,0,0,0,0,-1)),(659,(-1,0,0,0,0,0))]
def typedRow945 : LPoly := [(629,(-1,0,0,0,1,0)),(-46,(-1,0,0,0,1,1)),(49,(-1,0,0,1,0,-1)),(113,(-1,0,0,1,1,0)),(5,(-1,0,1,-1,0,0)),(1,(-1,0,1,-1,0,1)),(6,(-1,0,1,-1,1,1)),(42,(-1,0,1,0,0,0)),(56,(-1,0,1,0,1,0)),(-1,(-1,0,1,0,1,1)),(1,(-1,0,1,1,0,-1)),(5,(-1,0,1,1,1,0)),(16,(-1,1,0,-1,1,1)),(86,(-1,1,0,0,1,0)),(-4,(-1,1,0,0,1,1)),(12,(-1,1,0,1,1,0)),(1,(-1,1,1,-1,1,1)),(21,(-1,1,1,0,1,0)),(1,(-1,1,1,1,1,0)),(1,(0,-1,-1,-1,-1,0))]
def typedRow946 : LPoly := [(5,(0,-1,-1,-1,0,0)),(5,(0,-1,-1,-1,0,1)),(-5,(0,-1,-1,0,-1,0)),(183,(0,-1,-1,0,0,0)),(5,(0,-1,-1,1,0,-1)),(5,(0,-1,-1,1,0,0)),(12,(0,-1,0,-1,-1,0)),(29,(0,-1,0,-1,0,0)),(21,(0,-1,0,-1,0,1)),(-5,(0,-1,0,0,-1,-1)),(-24,(0,-1,0,0,-1,0)),(4,(0,-1,0,0,0,-1)),(443,(0,-1,0,0,0,0)),(4,(0,-1,0,0,0,1)),(-4,(0,-1,0,1,-1,-1)),(21,(0,-1,0,1,0,-1)),(29,(0,-1,0,1,0,0)),(-1,(0,0,-1,-1,-1,0)),(51,(0,0,-1,-1,0,0)),(62,(0,0,-1,-1,0,1))]
def typedRow947 : LPoly := [(5,(0,0,-1,0,-1,0)),(6,(0,0,-1,0,0,-1)),(1194,(0,0,-1,0,0,0)),(6,(0,0,-1,0,0,1)),(5,(0,0,-1,0,1,0)),(62,(0,0,-1,1,0,-1)),(51,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,1,0)),(-31,(0,0,0,-1,-1,0)),(701,(0,0,0,-1,0,0)),(859,(0,0,0,-1,0,1)),(20,(0,0,0,-1,1,1)),(20,(0,0,0,0,-1,-1)),(110,(0,0,0,0,-1,0)),(182,(0,0,0,0,0,-1)),(10388,(0,0,0,0,0,0)),(182,(0,0,0,0,0,1)),(110,(0,0,0,0,1,0)),(20,(0,0,0,0,1,1)),(20,(0,0,0,1,-1,-1))]
def typedRow948 : LPoly := [(859,(0,0,0,1,0,-1)),(701,(0,0,0,1,0,0)),(-31,(0,0,0,1,1,0)),(-1,(0,0,1,-1,-1,0)),(51,(0,0,1,-1,0,0)),(62,(0,0,1,-1,0,1)),(5,(0,0,1,0,-1,0)),(6,(0,0,1,0,0,-1)),(1194,(0,0,1,0,0,0)),(6,(0,0,1,0,0,1)),(5,(0,0,1,0,1,0)),(62,(0,0,1,1,0,-1)),(51,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(29,(0,1,0,-1,0,0)),(21,(0,1,0,-1,0,1)),(-4,(0,1,0,-1,1,1)),(4,(0,1,0,0,0,-1)),(443,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1))]
def typedRow949 : LPoly := [(-24,(0,1,0,0,1,0)),(-5,(0,1,0,0,1,1)),(21,(0,1,0,1,0,-1)),(29,(0,1,0,1,0,0)),(12,(0,1,0,1,1,0)),(5,(0,1,1,-1,0,0)),(5,(0,1,1,-1,0,1)),(183,(0,1,1,0,0,0)),(-5,(0,1,1,0,1,0)),(5,(0,1,1,1,0,-1)),(5,(0,1,1,1,0,0)),(1,(0,1,1,1,1,0)),(1,(1,-1,-1,-1,-1,0)),(21,(1,-1,-1,0,-1,0)),(1,(1,-1,-1,1,-1,-1)),(12,(1,-1,0,-1,-1,0)),(-4,(1,-1,0,0,-1,-1)),(86,(1,-1,0,0,-1,0)),(16,(1,-1,0,1,-1,-1)),(5,(1,0,-1,-1,-1,0))]
def typedRow950 : LPoly := [(1,(1,0,-1,-1,0,1)),(-1,(1,0,-1,0,-1,-1)),(56,(1,0,-1,0,-1,0)),(42,(1,0,-1,0,0,0)),(6,(1,0,-1,1,-1,-1)),(1,(1,0,-1,1,0,-1)),(5,(1,0,-1,1,0,0)),(113,(1,0,0,-1,-1,0)),(49,(1,0,0,-1,0,1)),(-46,(1,0,0,0,-1,-1)),(629,(1,0,0,0,-1,0)),(659,(1,0,0,0,0,0)),(25,(1,0,0,0,0,1)),(166,(1,0,0,1,-1,-1)),(49,(1,0,0,1,0,-1)),(150,(1,0,0,1,0,0)),(5,(1,0,1,-1,-1,0)),(1,(1,0,1,-1,0,1)),(-1,(1,0,1,0,-1,-1)),(56,(1,0,1,0,-1,0))]
def typedRow951 : LPoly := [(42,(1,0,1,0,0,0)),(6,(1,0,1,1,-1,-1)),(1,(1,0,1,1,0,-1)),(5,(1,0,1,1,0,0)),(4,(1,1,0,-1,0,1)),(99,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(4,(1,1,0,1,0,-1)),(16,(1,1,0,1,0,0)),(25,(1,1,1,0,0,0)),(1,(1,1,1,1,0,0))]
def typedRow952 : LPoly := (((typedRow944++typedRow945)++(typedRow946++typedRow947))++((typedRow948++typedRow949)++(typedRow950++typedRow951)))
def typedRow953 : LPoly := [(4,(-1,-1,-1,-1,0,0)),(1,(-1,-1,-1,-1,0,1)),(23,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,1,0,-1)),(13,(-1,-1,0,-1,0,0)),(4,(-1,-1,0,-1,0,1)),(3,(-1,-1,0,0,0,-1)),(38,(-1,-1,0,0,0,0)),(4,(-1,-1,0,1,0,-1)),(6,(-1,0,-1,-1,0,0)),(2,(-1,0,-1,-1,0,1)),(10,(-1,0,-1,-1,1,1)),(1,(-1,0,-1,0,0,-1)),(19,(-1,0,-1,0,0,0)),(35,(-1,0,-1,0,1,0)),(-3,(-1,0,-1,0,1,1)),(2,(-1,0,-1,1,0,-1)),(7,(-1,0,-1,1,1,0)),(65,(-1,0,0,-1,0,0)),(30,(-1,0,0,-1,0,1))]
def typedRow954 : LPoly := [(78,(-1,0,0,-1,1,1)),(24,(-1,0,0,0,0,-1)),(174,(-1,0,0,0,0,0)),(173,(-1,0,0,0,1,0)),(-21,(-1,0,0,0,1,1)),(30,(-1,0,0,1,0,-1)),(44,(-1,0,0,1,1,0)),(6,(-1,0,1,-1,0,0)),(2,(-1,0,1,-1,0,1)),(10,(-1,0,1,-1,1,1)),(1,(-1,0,1,0,0,-1)),(19,(-1,0,1,0,0,0)),(35,(-1,0,1,0,1,0)),(-3,(-1,0,1,0,1,1)),(2,(-1,0,1,1,0,-1)),(7,(-1,0,1,1,1,0)),(13,(-1,1,0,-1,1,1)),(35,(-1,1,0,0,1,0)),(-4,(-1,1,0,0,1,1)),(9,(-1,1,0,1,1,0))]
def typedRow955 : LPoly := [(4,(-1,1,1,-1,1,1)),(20,(-1,1,1,0,1,0)),(-1,(-1,1,1,0,1,1)),(3,(-1,1,1,1,1,0)),(3,(0,-1,-1,-1,-1,0)),(7,(0,-1,-1,-1,0,0)),(5,(0,-1,-1,-1,0,1)),(-1,(0,-1,-1,0,-1,-1)),(-6,(0,-1,-1,0,-1,0)),(1,(0,-1,-1,0,0,-1)),(83,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1)),(-1,(0,-1,-1,1,-1,-1)),(5,(0,-1,-1,1,0,-1)),(7,(0,-1,-1,1,0,0)),(9,(0,-1,0,-1,-1,0)),(16,(0,-1,0,-1,0,0)),(8,(0,-1,0,-1,0,1)),(-7,(0,-1,0,0,-1,-1)),(-9,(0,-1,0,0,-1,0))]
def typedRow956 : LPoly := [(4,(0,-1,0,0,0,-1)),(116,(0,-1,0,0,0,0)),(4,(0,-1,0,0,0,1)),(-4,(0,-1,0,1,-1,-1)),(8,(0,-1,0,1,0,-1)),(16,(0,-1,0,1,0,0)),(-2,(0,0,-1,-1,-1,0)),(29,(0,0,-1,-1,0,0)),(37,(0,0,-1,-1,0,1)),(1,(0,0,-1,-1,1,1)),(1,(0,0,-1,0,-1,-1)),(6,(0,0,-1,0,-1,0)),(9,(0,0,-1,0,0,-1)),(337,(0,0,-1,0,0,0)),(9,(0,0,-1,0,0,1)),(6,(0,0,-1,0,1,0)),(1,(0,0,-1,0,1,1)),(1,(0,0,-1,1,-1,-1)),(37,(0,0,-1,1,0,-1)),(29,(0,0,-1,1,0,0))]
def typedRow957 : LPoly := [(-2,(0,0,-1,1,1,0)),(-10,(0,0,0,-1,-1,0)),(192,(0,0,0,-1,0,0)),(240,(0,0,0,-1,0,1)),(18,(0,0,0,-1,1,1)),(18,(0,0,0,0,-1,-1)),(43,(0,0,0,0,-1,0)),(79,(0,0,0,0,0,-1)),(1736,(0,0,0,0,0,0)),(79,(0,0,0,0,0,1)),(43,(0,0,0,0,1,0)),(18,(0,0,0,0,1,1)),(18,(0,0,0,1,-1,-1)),(240,(0,0,0,1,0,-1)),(192,(0,0,0,1,0,0)),(-10,(0,0,0,1,1,0)),(-2,(0,0,1,-1,-1,0)),(29,(0,0,1,-1,0,0)),(37,(0,0,1,-1,0,1)),(1,(0,0,1,-1,1,1))]
def typedRow958 : LPoly := [(1,(0,0,1,0,-1,-1)),(6,(0,0,1,0,-1,0)),(9,(0,0,1,0,0,-1)),(337,(0,0,1,0,0,0)),(9,(0,0,1,0,0,1)),(6,(0,0,1,0,1,0)),(1,(0,0,1,0,1,1)),(1,(0,0,1,1,-1,-1)),(37,(0,0,1,1,0,-1)),(29,(0,0,1,1,0,0)),(-2,(0,0,1,1,1,0)),(16,(0,1,0,-1,0,0)),(8,(0,1,0,-1,0,1)),(-4,(0,1,0,-1,1,1)),(4,(0,1,0,0,0,-1)),(116,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-9,(0,1,0,0,1,0)),(-7,(0,1,0,0,1,1)),(8,(0,1,0,1,0,-1))]
def typedRow959 : LPoly := [(16,(0,1,0,1,0,0)),(9,(0,1,0,1,1,0)),(7,(0,1,1,-1,0,0)),(5,(0,1,1,-1,0,1)),(-1,(0,1,1,-1,1,1)),(1,(0,1,1,0,0,-1)),(83,(0,1,1,0,0,0)),(1,(0,1,1,0,0,1)),(-6,(0,1,1,0,1,0)),(-1,(0,1,1,0,1,1)),(5,(0,1,1,1,0,-1)),(7,(0,1,1,1,0,0)),(3,(0,1,1,1,1,0)),(3,(1,-1,-1,-1,-1,0)),(-1,(1,-1,-1,0,-1,-1)),(20,(1,-1,-1,0,-1,0)),(4,(1,-1,-1,1,-1,-1)),(9,(1,-1,0,-1,-1,0)),(-4,(1,-1,0,0,-1,-1)),(35,(1,-1,0,0,-1,0))]
def typedRow960 : LPoly := [(13,(1,-1,0,1,-1,-1)),(7,(1,0,-1,-1,-1,0)),(2,(1,0,-1,-1,0,1)),(-3,(1,0,-1,0,-1,-1)),(35,(1,0,-1,0,-1,0)),(19,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(10,(1,0,-1,1,-1,-1)),(2,(1,0,-1,1,0,-1)),(6,(1,0,-1,1,0,0)),(44,(1,0,0,-1,-1,0)),(30,(1,0,0,-1,0,1)),(-21,(1,0,0,0,-1,-1)),(173,(1,0,0,0,-1,0)),(174,(1,0,0,0,0,0)),(24,(1,0,0,0,0,1)),(78,(1,0,0,1,-1,-1)),(30,(1,0,0,1,0,-1)),(65,(1,0,0,1,0,0)),(7,(1,0,1,-1,-1,0))]
def typedRow961 : LPoly := [(2,(1,0,1,-1,0,1)),(-3,(1,0,1,0,-1,-1)),(35,(1,0,1,0,-1,0)),(19,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(10,(1,0,1,1,-1,-1)),(2,(1,0,1,1,0,-1)),(6,(1,0,1,1,0,0)),(4,(1,1,0,-1,0,1)),(38,(1,1,0,0,0,0)),(3,(1,1,0,0,0,1)),(4,(1,1,0,1,0,-1)),(13,(1,1,0,1,0,0)),(1,(1,1,1,-1,0,1)),(23,(1,1,1,0,0,0)),(1,(1,1,1,1,0,-1)),(4,(1,1,1,1,0,0))]
def typedRow962 : LPoly := (((typedRow953++typedRow954)++(typedRow955++typedRow956))++((typedRow957++typedRow958)++(typedRow959++(typedRow960++typedRow961))))
def typedRow963 : LPoly := [(3,(-1,-1,-1,-1,0,0)),(1,(-1,-1,-1,-1,0,1)),(1,(-1,-1,-1,0,0,-1)),(5,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,1,0,-1)),(3,(-1,-1,0,-1,0,0)),(1,(-1,-1,0,-1,0,1)),(1,(-1,-1,0,0,0,-1)),(5,(-1,-1,0,0,0,0)),(1,(-1,-1,0,1,0,-1)),(1,(-1,0,-1,-1,0,0)),(1,(-1,0,-1,-1,0,1)),(4,(-1,0,-1,-1,1,1)),(1,(-1,0,-1,0,0,-1)),(2,(-1,0,-1,0,0,0)),(6,(-1,0,-1,0,1,0)),(-1,(-1,0,-1,0,1,1)),(1,(-1,0,-1,1,0,-1)),(2,(-1,0,-1,1,1,0)),(8,(-1,0,0,-1,0,0))]
def typedRow964 : LPoly := [(6,(-1,0,0,-1,0,1)),(11,(-1,0,0,-1,1,1)),(6,(-1,0,0,0,0,-1)),(15,(-1,0,0,0,0,0)),(15,(-1,0,0,0,1,0)),(-2,(-1,0,0,0,1,1)),(6,(-1,0,0,1,0,-1)),(4,(-1,0,0,1,1,0)),(1,(-1,0,1,-1,0,0)),(1,(-1,0,1,-1,0,1)),(4,(-1,0,1,-1,1,1)),(1,(-1,0,1,0,0,-1)),(2,(-1,0,1,0,0,0)),(6,(-1,0,1,0,1,0)),(-1,(-1,0,1,0,1,1)),(1,(-1,0,1,1,0,-1)),(2,(-1,0,1,1,1,0)),(3,(-1,1,0,-1,1,1)),(5,(-1,1,0,0,1,0)),(-1,(-1,1,0,0,1,1))]
def typedRow965 : LPoly := [(2,(-1,1,0,1,1,0)),(3,(-1,1,1,-1,1,1)),(5,(-1,1,1,0,1,0)),(-1,(-1,1,1,0,1,1)),(2,(-1,1,1,1,1,0)),(2,(0,-1,-1,-1,-1,0)),(3,(0,-1,-1,-1,0,0)),(1,(0,-1,-1,-1,0,1)),(-2,(0,-1,-1,0,-1,-1)),(-1,(0,-1,-1,0,-1,0)),(1,(0,-1,-1,0,0,-1)),(11,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1)),(-1,(0,-1,-1,1,-1,-1)),(1,(0,-1,-1,1,0,-1)),(3,(0,-1,-1,1,0,0)),(2,(0,-1,0,-1,-1,0)),(3,(0,-1,0,-1,0,0)),(1,(0,-1,0,-1,0,1)),(-2,(0,-1,0,0,-1,-1))]
def typedRow966 : LPoly := [(-1,(0,-1,0,0,-1,0)),(1,(0,-1,0,0,0,-1)),(11,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(-1,(0,-1,0,1,-1,-1)),(1,(0,-1,0,1,0,-1)),(3,(0,-1,0,1,0,0)),(5,(0,0,-1,-1,0,0)),(7,(0,0,-1,-1,0,1)),(1,(0,0,-1,-1,1,1)),(1,(0,0,-1,0,-1,-1)),(1,(0,0,-1,0,-1,0)),(3,(0,0,-1,0,0,-1)),(29,(0,0,-1,0,0,0)),(3,(0,0,-1,0,0,1)),(1,(0,0,-1,0,1,0)),(1,(0,0,-1,0,1,1)),(1,(0,0,-1,1,-1,-1)),(7,(0,0,-1,1,0,-1)),(5,(0,0,-1,1,0,0))]
def typedRow967 : LPoly := [(16,(0,0,0,-1,0,0)),(22,(0,0,0,-1,0,1)),(5,(0,0,0,-1,1,1)),(5,(0,0,0,0,-1,-1)),(5,(0,0,0,0,-1,0)),(10,(0,0,0,0,0,-1)),(93,(0,0,0,0,0,0)),(10,(0,0,0,0,0,1)),(5,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(5,(0,0,0,1,-1,-1)),(22,(0,0,0,1,0,-1)),(16,(0,0,0,1,0,0)),(5,(0,0,1,-1,0,0)),(7,(0,0,1,-1,0,1)),(1,(0,0,1,-1,1,1)),(1,(0,0,1,0,-1,-1)),(1,(0,0,1,0,-1,0)),(3,(0,0,1,0,0,-1)),(29,(0,0,1,0,0,0))]
def typedRow968 : LPoly := [(3,(0,0,1,0,0,1)),(1,(0,0,1,0,1,0)),(1,(0,0,1,0,1,1)),(1,(0,0,1,1,-1,-1)),(7,(0,0,1,1,0,-1)),(5,(0,0,1,1,0,0)),(3,(0,1,0,-1,0,0)),(1,(0,1,0,-1,0,1)),(-1,(0,1,0,-1,1,1)),(1,(0,1,0,0,0,-1)),(11,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(-1,(0,1,0,0,1,0)),(-2,(0,1,0,0,1,1)),(1,(0,1,0,1,0,-1)),(3,(0,1,0,1,0,0)),(2,(0,1,0,1,1,0)),(3,(0,1,1,-1,0,0)),(1,(0,1,1,-1,0,1)),(-1,(0,1,1,-1,1,1))]
def typedRow969 : LPoly := [(1,(0,1,1,0,0,-1)),(11,(0,1,1,0,0,0)),(1,(0,1,1,0,0,1)),(-1,(0,1,1,0,1,0)),(-2,(0,1,1,0,1,1)),(1,(0,1,1,1,0,-1)),(3,(0,1,1,1,0,0)),(2,(0,1,1,1,1,0)),(2,(1,-1,-1,-1,-1,0)),(-1,(1,-1,-1,0,-1,-1)),(5,(1,-1,-1,0,-1,0)),(3,(1,-1,-1,1,-1,-1)),(2,(1,-1,0,-1,-1,0)),(-1,(1,-1,0,0,-1,-1)),(5,(1,-1,0,0,-1,0)),(3,(1,-1,0,1,-1,-1)),(2,(1,0,-1,-1,-1,0)),(1,(1,0,-1,-1,0,1)),(-1,(1,0,-1,0,-1,-1)),(6,(1,0,-1,0,-1,0))]
def typedRow970 : LPoly := [(2,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(4,(1,0,-1,1,-1,-1)),(1,(1,0,-1,1,0,-1)),(1,(1,0,-1,1,0,0)),(4,(1,0,0,-1,-1,0)),(6,(1,0,0,-1,0,1)),(-2,(1,0,0,0,-1,-1)),(15,(1,0,0,0,-1,0)),(15,(1,0,0,0,0,0)),(6,(1,0,0,0,0,1)),(11,(1,0,0,1,-1,-1)),(6,(1,0,0,1,0,-1)),(8,(1,0,0,1,0,0)),(2,(1,0,1,-1,-1,0)),(1,(1,0,1,-1,0,1)),(-1,(1,0,1,0,-1,-1)),(6,(1,0,1,0,-1,0)),(2,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1))]
def typedRow971 : LPoly := [(4,(1,0,1,1,-1,-1)),(1,(1,0,1,1,0,-1)),(1,(1,0,1,1,0,0)),(1,(1,1,0,-1,0,1)),(5,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(1,(1,1,0,1,0,-1)),(3,(1,1,0,1,0,0)),(1,(1,1,1,-1,0,1)),(5,(1,1,1,0,0,0)),(1,(1,1,1,0,0,1)),(1,(1,1,1,1,0,-1)),(3,(1,1,1,1,0,0))]
def typedRow972 : LPoly := (((typedRow963++typedRow964)++(typedRow965++typedRow966))++((typedRow967++typedRow968)++(typedRow969++(typedRow970++typedRow971))))
def SixDet16RootSum0Val : UPoly := [(0,typedRow917),(1,typedRow918),(2,typedRow919),(3,typedRow920),(4,typedRow921),(5,typedRow924),(6,typedRow929),(7,typedRow935),(8,typedRow943),(9,typedRow952),(10,typedRow962),(11,typedRow972)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16RootSum0Eq : addUP SixDet16RootTerm0Val SixDet16RootSum1Val = SixDet16RootSum0Val := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet16S0_0_1_2_3_4_5_6_7_8_9_10 : detFuel 11 SixDet16M [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] 0 = SixDet16UP := by
  change addUP (mulEntry (Entry.diag 2) (detFuel 10 SixDet16M [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] 1)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 10 SixDet16M [0, 2, 3, 4, 5, 6, 7, 8, 9, 10] 1))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, -1)) (detFuel 10 SixDet16M [0, 1, 2, 3, 4, 6, 7, 8, 9, 10] 1))) ([]))) = SixDet16UP
  rw [SixDet16S1_1_2_3_4_5_6_7_8_9_10, SixDet16S1_0_2_3_4_5_6_7_8_9_10, SixDet16S1_0_1_2_3_4_6_7_8_9_10]
  rw [SixDet16RootTerm0Eq, SixDet16RootTerm1Eq, SixDet16RootTerm2Eq]
  rw [SixDet16RootSum2Eq, SixDet16RootSum1Eq, SixDet16RootSum0Eq]
  rfl

lemma SixDet16Eq : detFuel 11 SixDet16M (List.finRange 11) 0 = SixDet16UP :=
  SixDet16S0_0_1_2_3_4_5_6_7_8_9_10
end Astra2.BenzenoidSix
end

section
namespace Astra2.BenzenoidSix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.BenzenoidFive (traceAbs_reindex_eq traceAbs_bipartite_le_of_det_le)
open scoped BigOperators Matrix ComplexConjugate
local instance instDecEdgeSixCase16 (H : Finset (ℤ × ℤ)) (u v : ℤ × ℤ × Bool) : Decidable (IsEdge H u v) := by
  unfold IsEdge; infer_instance

def SixCase16H : Finset (ℤ × ℤ) := {(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (2, -1)}
def SixCase16L : Fin 11 → ℤ × ℤ × Bool
  | ⟨0, _⟩ => (2, -2, false)
  | ⟨1, _⟩ => (1, -2, false)
  | ⟨2, _⟩ => (0, -2, false)
  | ⟨3, _⟩ => (-1, -1, false)
  | ⟨4, _⟩ => (0, -1, false)
  | ⟨5, _⟩ => (1, -1, false)
  | ⟨6, _⟩ => (-1, 0, false)
  | ⟨7, _⟩ => (0, 0, false)
  | ⟨8, _⟩ => (-1, 1, false)
  | ⟨9, _⟩ => (-1, 2, false)
  | ⟨10, _⟩ => (0, 1, false)
def SixCase16R : Fin 12 → ℤ × ℤ × Bool
  | ⟨0, _⟩ => (-1, 0, true)
  | ⟨1, _⟩ => (-1, 1, true)
  | ⟨2, _⟩ => (-1, 2, true)
  | ⟨3, _⟩ => (0, -1, true)
  | ⟨4, _⟩ => (0, 0, true)
  | ⟨5, _⟩ => (0, 1, true)
  | ⟨6, _⟩ => (0, 2, true)
  | ⟨7, _⟩ => (1, -2, true)
  | ⟨8, _⟩ => (1, -1, true)
  | ⟨9, _⟩ => (1, 0, true)
  | ⟨10, _⟩ => (2, -2, true)
  | ⟨11, _⟩ => (2, -1, true)
def SixCase16V : Fin 11 ⊕ Fin 12 → ℤ × ℤ × Bool
  | Sum.inl i => SixCase16L i
  | Sum.inr j => SixCase16R j
def SixCase16Code (v : ℤ × ℤ × Bool) : Fin 11 ⊕ Fin 12 :=
  if v = (2, -2, false) then Sum.inl 0 else
  if v = (1, -2, false) then Sum.inl 1 else
  if v = (0, -2, false) then Sum.inl 2 else
  if v = (-1, -1, false) then Sum.inl 3 else
  if v = (0, -1, false) then Sum.inl 4 else
  if v = (1, -1, false) then Sum.inl 5 else
  if v = (-1, 0, false) then Sum.inl 6 else
  if v = (0, 0, false) then Sum.inl 7 else
  if v = (-1, 1, false) then Sum.inl 8 else
  if v = (-1, 2, false) then Sum.inl 9 else
  if v = (0, 1, false) then Sum.inl 10 else
  if v = (-1, 0, true) then Sum.inr 0 else
  if v = (-1, 1, true) then Sum.inr 1 else
  if v = (-1, 2, true) then Sum.inr 2 else
  if v = (0, -1, true) then Sum.inr 3 else
  if v = (0, 0, true) then Sum.inr 4 else
  if v = (0, 1, true) then Sum.inr 5 else
  if v = (0, 2, true) then Sum.inr 6 else
  if v = (1, -2, true) then Sum.inr 7 else
  if v = (1, -1, true) then Sum.inr 8 else
  if v = (1, 0, true) then Sum.inr 9 else
  if v = (2, -2, true) then Sum.inr 10 else
  if v = (2, -1, true) then Sum.inr 11 else
  Sum.inl 0
def SixCase16Adj (i : Fin 11) (j : Fin 12) : Bool :=
  match i.val, j.val with
  | 0, 10 => true
  | 0, 11 => true
  | 1, 7 => true
  | 1, 8 => true
  | 1, 10 => true
  | 2, 3 => true
  | 2, 7 => true
  | 3, 0 => true
  | 3, 3 => true
  | 4, 3 => true
  | 4, 4 => true
  | 4, 8 => true
  | 5, 8 => true
  | 5, 9 => true
  | 5, 11 => true
  | 6, 0 => true
  | 6, 1 => true
  | 6, 4 => true
  | 7, 4 => true
  | 7, 5 => true
  | 7, 9 => true
  | 8, 1 => true
  | 8, 2 => true
  | 8, 5 => true
  | 9, 2 => true
  | 9, 6 => true
  | 10, 5 => true
  | 10, 6 => true
  | _, _ => false
def SixCase16Vec (i : Fin 11) (j : Fin 12) : Exp6 :=
  match i.val, j.val with
  | 4, 4 => (1, 0, 0, 0, 0, 0)
  | 7, 5 => (0, 1, 0, 0, 0, 0)
  | 10, 6 => (0, 0, 1, 0, 0, 0)
  | 1, 8 => (0, 0, 0, 1, 0, 0)
  | 5, 9 => (0, 0, 0, 0, 1, 0)
  | 0, 11 => (0, 0, 0, 0, 0, 1)
  | _, _ => zeroVec
def SixCase16M (i k : Fin 11) : Entry :=
  match i.val, k.val with
  | 0, 0 => Entry.diag 2
  | 0, 1 => Entry.off (0, 0, 0, 0, 0, 0)
  | 0, 5 => Entry.off (0, 0, 0, 0, 0, 1)
  | 1, 0 => Entry.off (0, 0, 0, 0, 0, 0)
  | 1, 1 => Entry.diag 3
  | 1, 2 => Entry.off (0, 0, 0, 0, 0, 0)
  | 1, 4 => Entry.off (0, 0, 0, 1, 0, 0)
  | 1, 5 => Entry.off (0, 0, 0, 1, 0, 0)
  | 2, 1 => Entry.off (0, 0, 0, 0, 0, 0)
  | 2, 2 => Entry.diag 2
  | 2, 3 => Entry.off (0, 0, 0, 0, 0, 0)
  | 2, 4 => Entry.off (0, 0, 0, 0, 0, 0)
  | 3, 2 => Entry.off (0, 0, 0, 0, 0, 0)
  | 3, 3 => Entry.diag 2
  | 3, 4 => Entry.off (0, 0, 0, 0, 0, 0)
  | 3, 6 => Entry.off (0, 0, 0, 0, 0, 0)
  | 4, 1 => Entry.off (0, 0, 0, -1, 0, 0)
  | 4, 2 => Entry.off (0, 0, 0, 0, 0, 0)
  | 4, 3 => Entry.off (0, 0, 0, 0, 0, 0)
  | 4, 4 => Entry.diag 3
  | 4, 5 => Entry.off (0, 0, 0, 0, 0, 0)
  | 4, 6 => Entry.off (1, 0, 0, 0, 0, 0)
  | 4, 7 => Entry.off (1, 0, 0, 0, 0, 0)
  | 5, 0 => Entry.off (0, 0, 0, 0, 0, -1)
  | 5, 1 => Entry.off (0, 0, 0, -1, 0, 0)
  | 5, 4 => Entry.off (0, 0, 0, 0, 0, 0)
  | 5, 5 => Entry.diag 3
  | 5, 7 => Entry.off (0, 0, 0, 0, 1, 0)
  | 6, 3 => Entry.off (0, 0, 0, 0, 0, 0)
  | 6, 4 => Entry.off (-1, 0, 0, 0, 0, 0)
  | 6, 6 => Entry.diag 3
  | 6, 7 => Entry.off (0, 0, 0, 0, 0, 0)
  | 6, 8 => Entry.off (0, 0, 0, 0, 0, 0)
  | 7, 4 => Entry.off (-1, 0, 0, 0, 0, 0)
  | 7, 5 => Entry.off (0, 0, 0, 0, -1, 0)
  | 7, 6 => Entry.off (0, 0, 0, 0, 0, 0)
  | 7, 7 => Entry.diag 3
  | 7, 8 => Entry.off (0, 1, 0, 0, 0, 0)
  | 7, 10 => Entry.off (0, 1, 0, 0, 0, 0)
  | 8, 6 => Entry.off (0, 0, 0, 0, 0, 0)
  | 8, 7 => Entry.off (0, -1, 0, 0, 0, 0)
  | 8, 8 => Entry.diag 3
  | 8, 9 => Entry.off (0, 0, 0, 0, 0, 0)
  | 8, 10 => Entry.off (0, 0, 0, 0, 0, 0)
  | 9, 8 => Entry.off (0, 0, 0, 0, 0, 0)
  | 9, 9 => Entry.diag 2
  | 9, 10 => Entry.off (0, 0, -1, 0, 0, 0)
  | 10, 7 => Entry.off (0, -1, 0, 0, 0, 0)
  | 10, 8 => Entry.off (0, 0, 0, 0, 0, 0)
  | 10, 9 => Entry.off (0, 0, 1, 0, 0, 0)
  | 10, 10 => Entry.diag 2
  | _, _ => Entry.zero
def SixCase16Gauge (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) : ℤ × ℤ × Bool → ℝ := fun v =>
  if v = (2, -2, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -2, false) (0, -1, true)) + θ (0, -2, false) (1, -2, true) + (-θ (1, -2, false) (1, -2, true)) + θ (1, -2, false) (2, -2, true) + (-θ (2, -2, false) (2, -2, true)) else
  if v = (1, -2, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -2, false) (0, -1, true)) + θ (0, -2, false) (1, -2, true) + (-θ (1, -2, false) (1, -2, true)) else
  if v = (0, -2, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -2, false) (0, -1, true)) else
  if v = (-1, -1, false) then 0 else
  if v = (0, -1, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) else
  if v = (1, -1, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) + θ (0, -1, false) (1, -1, true) + (-θ (1, -1, false) (1, -1, true)) else
  if v = (-1, 0, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) else
  if v = (0, 0, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) + (-θ (0, 0, false) (0, 0, true)) else
  if v = (-1, 1, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) else
  if v = (-1, 2, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (-1, 2, true) + (-θ (-1, 2, false) (-1, 2, true)) else
  if v = (0, 1, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (0, 1, true) + (-θ (0, 1, false) (0, 1, true)) else
  if v = (-1, 0, true) then θ (-1, -1, false) (-1, 0, true) else
  if v = (-1, 1, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) else
  if v = (-1, 2, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (-1, 2, true) else
  if v = (0, -1, true) then θ (-1, -1, false) (0, -1, true) else
  if v = (0, 0, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) else
  if v = (0, 1, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (0, 1, true) else
  if v = (0, 2, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (-1, 2, true) + (-θ (-1, 2, false) (-1, 2, true)) + θ (-1, 2, false) (0, 2, true) else
  if v = (1, -2, true) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -2, false) (0, -1, true)) + θ (0, -2, false) (1, -2, true) else
  if v = (1, -1, true) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) + θ (0, -1, false) (1, -1, true) else
  if v = (1, 0, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) + (-θ (0, 0, false) (0, 0, true)) + θ (0, 0, false) (1, 0, true) else
  if v = (2, -2, true) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -2, false) (0, -1, true)) + θ (0, -2, false) (1, -2, true) + (-θ (1, -2, false) (1, -2, true)) + θ (1, -2, false) (2, -2, true) else
  if v = (2, -1, true) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) + θ (0, -1, false) (1, -1, true) + (-θ (1, -1, false) (1, -1, true)) + θ (1, -1, false) (2, -1, true) else
  0
def SixCase16Flux (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) : Fin 6 → ℝ
  | ⟨0, _⟩ => θ (0, -1, false) (0, 0, true) + SixCase16Gauge θ (0, -1, false) - SixCase16Gauge θ (0, 0, true)
  | ⟨1, _⟩ => θ (0, 0, false) (0, 1, true) + SixCase16Gauge θ (0, 0, false) - SixCase16Gauge θ (0, 1, true)
  | ⟨2, _⟩ => θ (0, 1, false) (0, 2, true) + SixCase16Gauge θ (0, 1, false) - SixCase16Gauge θ (0, 2, true)
  | ⟨3, _⟩ => θ (1, -2, false) (1, -1, true) + SixCase16Gauge θ (1, -2, false) - SixCase16Gauge θ (1, -1, true)
  | ⟨4, _⟩ => θ (1, -1, false) (1, 0, true) + SixCase16Gauge θ (1, -1, false) - SixCase16Gauge θ (1, 0, true)
  | ⟨5, _⟩ => θ (2, -2, false) (2, -1, true) + SixCase16Gauge θ (2, -2, false) - SixCase16Gauge θ (2, -1, true)
lemma SixCase16Code_left : Function.LeftInverse SixCase16Code SixCase16V := by
  have h : ∀ x : Fin 11 ⊕ Fin 12, SixCase16Code (SixCase16V x) = x := by decide
  exact h

lemma SixCase16V_mem (x : Fin 11 ⊕ Fin 12) : SixCase16V x ∈ verts SixCase16H := by
  have h : ∀ x : Fin 11 ⊕ Fin 12, SixCase16V x ∈ verts SixCase16H := by decide
  exact h x

lemma SixCase16V_card : Fintype.card (Fin 11 ⊕ Fin 12) = (verts SixCase16H).card := by decide

noncomputable def SixCase16Equiv : Fin 11 ⊕ Fin 12 ≃ verts SixCase16H :=
  Equiv.ofBijective (fun x => ⟨SixCase16V x, SixCase16V_mem x⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ h => SixCase16Code_left.injective (congrArg Subtype.val h), by rw [Fintype.card_coe]; exact SixCase16V_card⟩)

lemma SixCase16Edge_LL (i j : Fin 11) : ¬ IsEdge SixCase16H (SixCase16L i) (SixCase16L j) := by
  have h : ∀ i j : Fin 11, ¬ IsEdge SixCase16H (SixCase16L i) (SixCase16L j) := by decide
  exact h i j
lemma SixCase16Edge_RR (i j : Fin 12) : ¬ IsEdge SixCase16H (SixCase16R i) (SixCase16R j) := by
  have h : ∀ i j : Fin 12, ¬ IsEdge SixCase16H (SixCase16R i) (SixCase16R j) := by decide
  exact h i j
lemma SixCase16Edge_LR (i : Fin 11) (j : Fin 12) : IsEdge SixCase16H (SixCase16L i) (SixCase16R j) ↔ SixCase16Adj i j=true := by
  have h : ∀ (i : Fin 11) (j : Fin 12), IsEdge SixCase16H (SixCase16L i) (SixCase16R j) ↔ SixCase16Adj i j=true := by decide
  exact h i j
lemma SixCase16Edge_RL (j : Fin 12) (i : Fin 11) : IsEdge SixCase16H (SixCase16R j) (SixCase16L i) ↔ SixCase16Adj i j=true := by
  have h : ∀ (i : Fin 11) (j : Fin 12), IsEdge SixCase16H (SixCase16R j) (SixCase16L i) ↔ SixCase16Adj i j=true := by decide
  exact h i j

lemma SixCase16EdgePhaseRow0 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase16Adj 0 k=true) :
    θ (SixCase16L 0) (SixCase16R k) + SixCase16Gauge θ (SixCase16L 0) - SixCase16Gauge θ (SixCase16R k) =
      dotVec (SixCase16Vec 0 k) (SixCase16Flux θ) := by
  fin_cases k <;> simp [SixCase16Adj] at h <;>
    simp [SixCase16L,SixCase16R,SixCase16Gauge,SixCase16Vec,SixCase16Flux,dotVec,zeroVec] <;> try ring

lemma SixCase16EdgePhaseRow1 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase16Adj 1 k=true) :
    θ (SixCase16L 1) (SixCase16R k) + SixCase16Gauge θ (SixCase16L 1) - SixCase16Gauge θ (SixCase16R k) =
      dotVec (SixCase16Vec 1 k) (SixCase16Flux θ) := by
  fin_cases k <;> simp [SixCase16Adj] at h <;>
    simp [SixCase16L,SixCase16R,SixCase16Gauge,SixCase16Vec,SixCase16Flux,dotVec,zeroVec] <;> try ring

lemma SixCase16EdgePhaseRow2 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase16Adj 2 k=true) :
    θ (SixCase16L 2) (SixCase16R k) + SixCase16Gauge θ (SixCase16L 2) - SixCase16Gauge θ (SixCase16R k) =
      dotVec (SixCase16Vec 2 k) (SixCase16Flux θ) := by
  fin_cases k <;> simp [SixCase16Adj] at h <;>
    simp [SixCase16L,SixCase16R,SixCase16Gauge,SixCase16Vec,SixCase16Flux,dotVec,zeroVec] <;> try ring

lemma SixCase16EdgePhaseRow3 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase16Adj 3 k=true) :
    θ (SixCase16L 3) (SixCase16R k) + SixCase16Gauge θ (SixCase16L 3) - SixCase16Gauge θ (SixCase16R k) =
      dotVec (SixCase16Vec 3 k) (SixCase16Flux θ) := by
  fin_cases k <;> simp [SixCase16Adj] at h <;>
    simp [SixCase16L,SixCase16R,SixCase16Gauge,SixCase16Vec,SixCase16Flux,dotVec,zeroVec] <;> try ring

lemma SixCase16EdgePhaseRow4 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase16Adj 4 k=true) :
    θ (SixCase16L 4) (SixCase16R k) + SixCase16Gauge θ (SixCase16L 4) - SixCase16Gauge θ (SixCase16R k) =
      dotVec (SixCase16Vec 4 k) (SixCase16Flux θ) := by
  fin_cases k <;> simp [SixCase16Adj] at h <;>
    simp [SixCase16L,SixCase16R,SixCase16Gauge,SixCase16Vec,SixCase16Flux,dotVec,zeroVec] <;> try ring

lemma SixCase16EdgePhaseRow5 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase16Adj 5 k=true) :
    θ (SixCase16L 5) (SixCase16R k) + SixCase16Gauge θ (SixCase16L 5) - SixCase16Gauge θ (SixCase16R k) =
      dotVec (SixCase16Vec 5 k) (SixCase16Flux θ) := by
  fin_cases k <;> simp [SixCase16Adj] at h <;>
    simp [SixCase16L,SixCase16R,SixCase16Gauge,SixCase16Vec,SixCase16Flux,dotVec,zeroVec] <;> try ring

lemma SixCase16EdgePhaseRow6 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase16Adj 6 k=true) :
    θ (SixCase16L 6) (SixCase16R k) + SixCase16Gauge θ (SixCase16L 6) - SixCase16Gauge θ (SixCase16R k) =
      dotVec (SixCase16Vec 6 k) (SixCase16Flux θ) := by
  fin_cases k <;> simp [SixCase16Adj] at h <;>
    simp [SixCase16L,SixCase16R,SixCase16Gauge,SixCase16Vec,SixCase16Flux,dotVec,zeroVec] <;> try ring

lemma SixCase16EdgePhaseRow7 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase16Adj 7 k=true) :
    θ (SixCase16L 7) (SixCase16R k) + SixCase16Gauge θ (SixCase16L 7) - SixCase16Gauge θ (SixCase16R k) =
      dotVec (SixCase16Vec 7 k) (SixCase16Flux θ) := by
  fin_cases k <;> simp [SixCase16Adj] at h <;>
    simp [SixCase16L,SixCase16R,SixCase16Gauge,SixCase16Vec,SixCase16Flux,dotVec,zeroVec] <;> try ring

lemma SixCase16EdgePhaseRow8 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase16Adj 8 k=true) :
    θ (SixCase16L 8) (SixCase16R k) + SixCase16Gauge θ (SixCase16L 8) - SixCase16Gauge θ (SixCase16R k) =
      dotVec (SixCase16Vec 8 k) (SixCase16Flux θ) := by
  fin_cases k <;> simp [SixCase16Adj] at h <;>
    simp [SixCase16L,SixCase16R,SixCase16Gauge,SixCase16Vec,SixCase16Flux,dotVec,zeroVec] <;> try ring

lemma SixCase16EdgePhaseRow9 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase16Adj 9 k=true) :
    θ (SixCase16L 9) (SixCase16R k) + SixCase16Gauge θ (SixCase16L 9) - SixCase16Gauge θ (SixCase16R k) =
      dotVec (SixCase16Vec 9 k) (SixCase16Flux θ) := by
  fin_cases k <;> simp [SixCase16Adj] at h <;>
    simp [SixCase16L,SixCase16R,SixCase16Gauge,SixCase16Vec,SixCase16Flux,dotVec,zeroVec] <;> try ring

lemma SixCase16EdgePhaseRow10 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase16Adj 10 k=true) :
    θ (SixCase16L 10) (SixCase16R k) + SixCase16Gauge θ (SixCase16L 10) - SixCase16Gauge θ (SixCase16R k) =
      dotVec (SixCase16Vec 10 k) (SixCase16Flux θ) := by
  fin_cases k <;> simp [SixCase16Adj] at h <;>
    simp [SixCase16L,SixCase16R,SixCase16Gauge,SixCase16Vec,SixCase16Flux,dotVec,zeroVec] <;> try ring

lemma SixCase16Edge_phase (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) (i : Fin 11) (j : Fin 12) (h : SixCase16Adj i j=true) :
    θ (SixCase16L i) (SixCase16R j) + SixCase16Gauge θ (SixCase16L i) - SixCase16Gauge θ (SixCase16R j) =
      dotVec (SixCase16Vec i j) (SixCase16Flux θ) := by
  fin_cases i
  · exact SixCase16EdgePhaseRow0 θ j h
  · exact SixCase16EdgePhaseRow1 θ j h
  · exact SixCase16EdgePhaseRow2 θ j h
  · exact SixCase16EdgePhaseRow3 θ j h
  · exact SixCase16EdgePhaseRow4 θ j h
  · exact SixCase16EdgePhaseRow5 θ j h
  · exact SixCase16EdgePhaseRow6 θ j h
  · exact SixCase16EdgePhaseRow7 θ j h
  · exact SixCase16EdgePhaseRow8 θ j h
  · exact SixCase16EdgePhaseRow9 θ j h
  · exact SixCase16EdgePhaseRow10 θ j h

lemma SixCase16Diag : ∀ i, SixCase16M i i = Entry.diag ((common SixCase16Adj i i).card : ℤ) := by
  intro i;fin_cases i <;> decide +kernel

lemma SixCase16OffRow0 : ∀ k, (0:Fin 11)≠k →
    (common SixCase16Adj (0:Fin 11) k=∅ ∧ SixCase16M (0:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase16Adj (0:Fin 11) k={j} ∧ SixCase16M (0:Fin 11) k=Entry.off (addVec (SixCase16Vec (0:Fin 11) j) (negVec (SixCase16Vec k j))) := by decide +kernel

lemma SixCase16OffRow1 : ∀ k, (1:Fin 11)≠k →
    (common SixCase16Adj (1:Fin 11) k=∅ ∧ SixCase16M (1:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase16Adj (1:Fin 11) k={j} ∧ SixCase16M (1:Fin 11) k=Entry.off (addVec (SixCase16Vec (1:Fin 11) j) (negVec (SixCase16Vec k j))) := by decide +kernel

lemma SixCase16OffRow2 : ∀ k, (2:Fin 11)≠k →
    (common SixCase16Adj (2:Fin 11) k=∅ ∧ SixCase16M (2:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase16Adj (2:Fin 11) k={j} ∧ SixCase16M (2:Fin 11) k=Entry.off (addVec (SixCase16Vec (2:Fin 11) j) (negVec (SixCase16Vec k j))) := by decide +kernel

lemma SixCase16OffRow3 : ∀ k, (3:Fin 11)≠k →
    (common SixCase16Adj (3:Fin 11) k=∅ ∧ SixCase16M (3:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase16Adj (3:Fin 11) k={j} ∧ SixCase16M (3:Fin 11) k=Entry.off (addVec (SixCase16Vec (3:Fin 11) j) (negVec (SixCase16Vec k j))) := by decide +kernel

lemma SixCase16OffRow4 : ∀ k, (4:Fin 11)≠k →
    (common SixCase16Adj (4:Fin 11) k=∅ ∧ SixCase16M (4:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase16Adj (4:Fin 11) k={j} ∧ SixCase16M (4:Fin 11) k=Entry.off (addVec (SixCase16Vec (4:Fin 11) j) (negVec (SixCase16Vec k j))) := by decide +kernel

lemma SixCase16OffRow5 : ∀ k, (5:Fin 11)≠k →
    (common SixCase16Adj (5:Fin 11) k=∅ ∧ SixCase16M (5:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase16Adj (5:Fin 11) k={j} ∧ SixCase16M (5:Fin 11) k=Entry.off (addVec (SixCase16Vec (5:Fin 11) j) (negVec (SixCase16Vec k j))) := by decide +kernel

lemma SixCase16OffRow6 : ∀ k, (6:Fin 11)≠k →
    (common SixCase16Adj (6:Fin 11) k=∅ ∧ SixCase16M (6:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase16Adj (6:Fin 11) k={j} ∧ SixCase16M (6:Fin 11) k=Entry.off (addVec (SixCase16Vec (6:Fin 11) j) (negVec (SixCase16Vec k j))) := by decide +kernel

lemma SixCase16OffRow7 : ∀ k, (7:Fin 11)≠k →
    (common SixCase16Adj (7:Fin 11) k=∅ ∧ SixCase16M (7:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase16Adj (7:Fin 11) k={j} ∧ SixCase16M (7:Fin 11) k=Entry.off (addVec (SixCase16Vec (7:Fin 11) j) (negVec (SixCase16Vec k j))) := by decide +kernel

lemma SixCase16OffRow8 : ∀ k, (8:Fin 11)≠k →
    (common SixCase16Adj (8:Fin 11) k=∅ ∧ SixCase16M (8:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase16Adj (8:Fin 11) k={j} ∧ SixCase16M (8:Fin 11) k=Entry.off (addVec (SixCase16Vec (8:Fin 11) j) (negVec (SixCase16Vec k j))) := by decide +kernel

lemma SixCase16OffRow9 : ∀ k, (9:Fin 11)≠k →
    (common SixCase16Adj (9:Fin 11) k=∅ ∧ SixCase16M (9:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase16Adj (9:Fin 11) k={j} ∧ SixCase16M (9:Fin 11) k=Entry.off (addVec (SixCase16Vec (9:Fin 11) j) (negVec (SixCase16Vec k j))) := by decide +kernel

lemma SixCase16OffRow10 : ∀ k, (10:Fin 11)≠k →
    (common SixCase16Adj (10:Fin 11) k=∅ ∧ SixCase16M (10:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase16Adj (10:Fin 11) k={j} ∧ SixCase16M (10:Fin 11) k=Entry.off (addVec (SixCase16Vec (10:Fin 11) j) (negVec (SixCase16Vec k j))) := by decide +kernel

lemma SixCase16Off : ∀ i k, i≠k →
    (common SixCase16Adj i k=∅ ∧ SixCase16M i k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase16Adj i k={j} ∧ SixCase16M i k=Entry.off (addVec (SixCase16Vec i j) (negVec (SixCase16Vec k j))) := by
  intro i
  fin_cases i
  · exact SixCase16OffRow0
  · exact SixCase16OffRow1
  · exact SixCase16OffRow2
  · exact SixCase16OffRow3
  · exact SixCase16OffRow4
  · exact SixCase16OffRow5
  · exact SixCase16OffRow6
  · exact SixCase16OffRow7
  · exact SixCase16OffRow8
  · exact SixCase16OffRow9
  · exact SixCase16OffRow10

lemma SixCase16NoDiag (i k : Fin 11) (d : ℤ) (h : SixCase16M i k=Entry.diag d) : i=k := by
  by_contra hn
  rcases SixCase16Off i k hn with ⟨_, hz⟩ | ⟨j,_,ho⟩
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


theorem SixCase16BoundFromPolys
    (up : UPoly) (cert : List CertRow)
    (detEq : detFuel 11 SixCase16M (List.finRange 11) 0 = up)
    (compEq : normUP up = normCert cert)
    (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) (hskew : ∀ u v, θ v u = -θ u v) :
    traceAbs (hamiltonian SixCase16H θ) ≤ traceAbs (hamiltonian SixCase16H fun _ _ => 0) := by
  rw [← OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1.traceAbs_gauge SixCase16H θ (SixCase16Gauge θ)]
  let B := codedB SixCase16Adj SixCase16Vec
  have hrew : ∀ φ : Fin 6 → ℝ, ∀ θ' : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
      (∀ u v, θ' v u = -θ' u v) →
      (∀ i j, SixCase16Adj i j = true → θ' (SixCase16L i) (SixCase16R j) = dotVec (SixCase16Vec i j) φ) →
      traceAbs (hamiltonian SixCase16H θ') = traceAbs (Matrix.fromBlocks (0 : Matrix (Fin 11) (Fin 11) ℂ) (B φ) (B φ)ᴴ (0 : Matrix (Fin 12) (Fin 12) ℂ)) := by
    intro φ θ' hsk' hph'
    apply traceAbs_reindex_eq SixCase16Equiv
    ext x y
    rcases x with i | j <;> rcases y with k | l
    · simp [Matrix.reindex_apply, Matrix.submatrix_apply, SixCase16Equiv, SixCase16V, hamiltonian, SixCase16Edge_LL]
    · change hamiltonian SixCase16H θ' ⟨SixCase16L i, SixCase16V_mem (Sum.inl i)⟩ ⟨SixCase16R l, SixCase16V_mem (Sum.inr l)⟩ = B φ i l
      simp only [hamiltonian, SixCase16Edge_LR, B,codedB,phaseEntry]
      split_ifs with h
      · rw [hph' i l h]
      · rfl
    · change hamiltonian SixCase16H θ' ⟨SixCase16R j, SixCase16V_mem (Sum.inr j)⟩ ⟨SixCase16L k, SixCase16V_mem (Sum.inl k)⟩ = star (B φ k j)
      simp only [hamiltonian, SixCase16Edge_RL, B,codedB,phaseEntry]
      split_ifs with h
      · rw [hsk' (SixCase16L k) (SixCase16R j), hph' k j h]
        exact sixScalarConjugate (dotVec (SixCase16Vec k j) φ)
      · simp
    · simp [Matrix.reindex_apply, Matrix.submatrix_apply, SixCase16Equiv, SixCase16V, hamiltonian, SixCase16Edge_RR]
  rw [hrew (SixCase16Flux θ) (fun u v => θ u v + SixCase16Gauge θ u - SixCase16Gauge θ v) (fun u v => by rw [hskew v u]; ring) (fun i j h => SixCase16Edge_phase θ i j h)]
  rw [hrew (fun _ => 0) (fun _ _ => 0) (fun _ _ => by ring) (fun i j _ => by simp [dotVec])]
  apply traceAbs_bipartite_le_of_det_le
  intro t ht
  have hd : ∀ φ : Fin 6 → ℝ, (Matrix.det ((1 : Matrix (Fin 11) (Fin 11) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B φ * (B φ)ᴴ))).re = evalUPR φ up (t ^ 2) := by
    intro φ
    have H := detFuel_eq_det (M := SixCase16M) (φ := φ) (u := ((t ^ 2 : ℝ) : ℂ)) (A := B φ * (B φ)ᴴ)
      (fun i => ⟨_, SixCase16Diag i⟩) SixCase16NoDiag
      (fun i k => BBH_eq SixCase16Adj SixCase16Vec SixCase16M SixCase16Diag SixCase16Off φ i k)
    rw [← H, detEq,evalUP_re]
  rw [hd (SixCase16Flux θ), hd (fun _ => 0)]
  exact evalUPR_le_cert (SixCase16Flux θ) up cert (t^2) (sq_nonneg t) compEq

end Astra2.BenzenoidSix
end
namespace Astra2.BenzenoidSix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
theorem SixCase16ActualBound
    (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (hskew : ∀ u v, θ v u = -θ u v) :
    traceAbs (hamiltonian SixCase16H θ) ≤ traceAbs (hamiltonian SixCase16H fun _ _=>0) := by
  apply SixCase16BoundFromPolys SixGap16UP SixGap16Cert _ SixGap16CompEq θ hskew
  have hm : SixCase16M=SixDet16M := rfl
  have hu : SixDet16UP=SixGap16UP := rfl
  rw [hm,←hu]
  exact SixDet16Eq

end Astra2.BenzenoidSix

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy Astra2.BenzenoidSix in
theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro θ hθ
  exact SixCase16ActualBound θ hθ
