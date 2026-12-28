import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib
/-!
# Exact pair of physical six-cell shapes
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
local instance BenzenoidSixGap22PartitionedV1LPDec : DecidableEq LPoly := lpDecEq

def SixGap22Row0 : LPoly := [(1,(0,0,0,0,0,0))]
def SixGap22CertRow0 : CertRow := ([],[])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap22CompRow0 :
    normGapLP SixGap22Row0 = normGapLP (compLP SixGap22CertRow0.1 SixGap22CertRow0.2) := by decide +kernel

def SixGap22Row1 : LPoly := [(28,(0,0,0,0,0,0))]
def SixGap22CertRow1 : CertRow := ([],[])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap22CompRow1 :
    normGapLP SixGap22Row1 = normGapLP (compLP SixGap22CertRow1.1 SixGap22CertRow1.2) := by decide +kernel

def SixGap22Row2 : LPoly := [(335,(0,0,0,0,0,0))]
def SixGap22CertRow2 : CertRow := ([],[])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap22CompRow2 :
    normGapLP SixGap22Row2 = normGapLP (compLP SixGap22CertRow2.1 SixGap22CertRow2.2) := by decide +kernel

def SixGap22Row3 : LPoly := [(1,(-1,0,0,0,0,0)),(1,(-1,0,0,1,0,0)),(1,(0,-1,0,0,0,0)),(1,(0,-1,0,0,1,0)),(1,(0,0,-1,0,0,0)),(1,(0,0,0,0,0,-1)),(2246,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,-1,0)),(1,(0,1,0,0,0,0)),(1,(1,0,0,-1,0,0)),(1,(1,0,0,0,0,0))]
def SixGap22CertRow3 : CertRow := ([],[(2,(0,0,0,0,0,-1)),(2,(0,1,0,0,-1,0)),(2,(1,0,0,-1,0,0)),(2,(0,0,-1,0,0,0)),(2,(0,-1,0,0,0,0)),(2,(-1,0,0,0,0,0))])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap22CompRow3 :
    normGapLP SixGap22Row3 = normGapLP (compLP SixGap22CertRow3.1 SixGap22CertRow3.2) := by decide +kernel

def SixGap22Row4 : LPoly := [(19,(-1,0,0,0,0,0)),(16,(-1,0,0,1,0,0)),(17,(0,-1,0,0,0,0)),(18,(0,-1,0,0,1,0)),(19,(0,0,-1,0,0,0)),(20,(0,0,0,0,0,-1)),(9298,(0,0,0,0,0,0)),(20,(0,0,0,0,0,1)),(19,(0,0,1,0,0,0)),(18,(0,1,0,0,-1,0)),(17,(0,1,0,0,0,0)),(16,(1,0,0,-1,0,0)),(19,(1,0,0,0,0,0))]
def SixGap22CertRow4 : CertRow := ([],[(40,(0,0,0,0,0,-1)),(36,(0,1,0,0,-1,0)),(32,(1,0,0,-1,0,0)),(38,(0,0,-1,0,0,0)),(34,(0,-1,0,0,0,0)),(38,(-1,0,0,0,0,0))])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap22CompRow4 :
    normGapLP SixGap22Row4 = normGapLP (compLP SixGap22CertRow4.1 SixGap22CertRow4.2) := by decide +kernel

def typedRow0 : LPoly := [(1,(-1,-1,0,0,0,0)),(1,(-1,-1,0,1,1,0)),(145,(-1,0,0,0,0,0)),(103,(-1,0,0,1,0,0)),(1,(-1,0,0,1,0,1)),(1,(-1,1,0,1,0,0)),(1,(0,-1,-1,0,0,0)),(117,(0,-1,0,0,0,0)),(131,(0,-1,0,0,1,0)),(1,(0,-1,1,0,1,0)),(144,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,0)),(161,(0,0,0,0,0,-1)),(24684,(0,0,0,0,0,0)),(161,(0,0,0,0,0,1)),(1,(0,0,0,0,1,0)),(1,(0,0,0,1,0,0)),(144,(0,0,1,0,0,0)),(1,(0,1,-1,0,-1,0))]
def typedRow1 : LPoly := [(131,(0,1,0,0,-1,0)),(117,(0,1,0,0,0,0)),(1,(0,1,1,0,0,0)),(1,(1,-1,0,-1,0,0)),(1,(1,0,0,-1,0,-1)),(103,(1,0,0,-1,0,0)),(145,(1,0,0,0,0,0)),(1,(1,1,0,-1,-1,0)),(1,(1,1,0,0,0,0))]
def SixGap22Row5 : LPoly := (typedRow0++typedRow1)
def SixGap22CertRow5 : CertRow := ([],[(322,(0,0,0,0,0,-1)),(262,(0,1,0,0,-1,0)),(206,(1,0,0,-1,0,0)),(2,(1,0,0,-1,0,-1)),(2,(1,1,0,-1,-1,0)),(288,(0,0,-1,0,0,0)),(2,(0,1,-1,0,-1,0)),(234,(0,-1,0,0,0,0)),(2,(0,0,0,0,-1,0)),(2,(1,-1,0,-1,0,0)),(2,(0,-1,-1,0,0,0)),(290,(-1,0,0,0,0,0)),(2,(0,0,0,-1,0,0)),(2,(-1,-1,0,0,0,0))])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap22CompRow5 :
    normGapLP SixGap22Row5 = normGapLP (compLP SixGap22CertRow5.1 SixGap22CertRow5.2) := by decide +kernel

def typedRow2 : LPoly := [(13,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,1,0)),(11,(-1,-1,0,1,1,0)),(1,(-1,0,-1,0,0,0)),(1,(-1,0,-1,1,0,0)),(1,(-1,0,0,0,0,-1)),(572,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1)),(344,(-1,0,0,1,0,0)),(13,(-1,0,0,1,0,1)),(-1,(-1,0,0,1,1,0)),(1,(-1,0,1,0,0,0)),(1,(-1,0,1,1,0,0)),(1,(-1,1,0,0,-1,0)),(10,(-1,1,0,1,0,0)),(13,(0,-1,-1,0,0,0)),(-1,(0,-1,0,-1,0,0)),(1,(0,-1,0,0,0,-1)),(421,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1))]
def typedRow3 : LPoly := [(1,(0,-1,0,0,1,-1)),(497,(0,-1,0,0,1,0)),(1,(0,-1,0,0,1,1)),(14,(0,-1,1,0,1,0)),(-1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,0,-1)),(561,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(12,(0,0,0,-1,0,0)),(12,(0,0,0,0,-1,0)),(673,(0,0,0,0,0,-1)),(42253,(0,0,0,0,0,0)),(673,(0,0,0,0,0,1)),(12,(0,0,0,0,1,0)),(12,(0,0,0,1,0,0)),(1,(0,0,1,0,0,-1)),(561,(0,0,1,0,0,0)),(1,(0,0,1,0,0,1)),(-1,(0,0,1,0,1,0)),(14,(0,1,-1,0,-1,0))]
def typedRow4 : LPoly := [(1,(0,1,0,0,-1,-1)),(497,(0,1,0,0,-1,0)),(1,(0,1,0,0,-1,1)),(1,(0,1,0,0,0,-1)),(421,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(-1,(0,1,0,1,0,0)),(13,(0,1,1,0,0,0)),(10,(1,-1,0,-1,0,0)),(1,(1,-1,0,0,1,0)),(1,(1,0,-1,-1,0,0)),(1,(1,0,-1,0,0,0)),(-1,(1,0,0,-1,-1,0)),(13,(1,0,0,-1,0,-1)),(344,(1,0,0,-1,0,0)),(1,(1,0,0,0,0,-1)),(572,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1)),(1,(1,0,1,-1,0,0)),(1,(1,0,1,0,0,0))]
def typedRow5 : LPoly := [(11,(1,1,0,-1,-1,0)),(1,(1,1,0,0,-1,0)),(13,(1,1,0,0,0,0))]
def SixGap22Row6 : LPoly := ((typedRow2++typedRow3)++(typedRow4++typedRow5))
def typedRow6 : Residual := [(1346,(0,0,0,0,0,-1)),(2,(0,1,0,0,-1,1)),(994,(0,1,0,0,-1,0)),(2,(0,1,0,0,-1,-1)),(684,(1,0,0,-1,0,0)),(26,(1,0,0,-1,0,-1)),(18,(1,1,0,-1,-1,0)),(2,(-1,0,-1,1,0,0)),(2,(0,0,-1,0,0,1)),(1122,(0,0,-1,0,0,0)),(2,(0,0,-1,0,0,-1)),(24,(0,1,-1,0,-1,0)),(2,(1,0,-1,-1,0,0)),(2,(0,-1,0,0,0,1)),(834,(0,-1,0,0,0,0)),(2,(0,-1,0,0,0,-1)),(24,(0,0,0,0,-1,0)),(20,(1,-1,0,-1,0,0)),(26,(0,-1,-1,0,0,0)),(2,(-1,0,1,0,0,0))]
def typedRow7 : Residual := [(2,(-1,-1,0,0,1,0)),(2,(-1,0,0,0,0,1)),(1144,(-1,0,0,0,0,0)),(2,(-1,0,0,0,0,-1)),(2,(-1,1,0,0,-1,0)),(24,(0,0,0,-1,0,0)),(2,(-1,0,-1,0,0,0)),(22,(-1,-1,0,0,0,0))]
def SixGap22CertRow6 : CertRow := ([(2,(1,1,0,-1,-1,0),(0,-1,0,0,0,0)),(2,(0,1,-1,0,-1,0),(0,-1,0,0,0,0)),(2,(1,0,0,-1,0,0),(-1,-1,0,0,0,0))],(typedRow6++typedRow7))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap22CompRow6 :
    normGapLP SixGap22Row6 = normGapLP (compLP SixGap22CertRow6.1 SixGap22CertRow6.2) := by decide +kernel

def typedRow8 : LPoly := [(1,(-1,-1,-1,0,0,0)),(64,(-1,-1,0,0,0,0)),(10,(-1,-1,0,0,1,0)),(46,(-1,-1,0,1,1,0)),(1,(-1,-1,0,1,1,1)),(1,(-1,-1,1,1,1,0)),(10,(-1,0,-1,0,0,0)),(8,(-1,0,-1,1,0,0)),(1,(-1,0,0,0,-1,0)),(12,(-1,0,0,0,0,-1)),(1250,(-1,0,0,0,0,0)),(12,(-1,0,0,0,0,1)),(640,(-1,0,0,1,0,0)),(63,(-1,0,0,1,0,1)),(-7,(-1,0,0,1,1,0)),(10,(-1,0,1,0,0,0)),(8,(-1,0,1,1,0,0)),(1,(-1,0,1,1,1,0)),(10,(-1,1,0,0,-1,0)),(38,(-1,1,0,1,0,0))]
def typedRow9 : LPoly := [(1,(-1,1,0,1,0,1)),(1,(-1,1,1,1,0,0)),(63,(0,-1,-1,0,0,0)),(-8,(0,-1,0,-1,0,0)),(9,(0,-1,0,0,0,-1)),(851,(0,-1,0,0,0,0)),(9,(0,-1,0,0,0,1)),(11,(0,-1,0,0,1,-1)),(1055,(0,-1,0,0,1,0)),(11,(0,-1,0,0,1,1)),(1,(0,-1,0,1,1,0)),(73,(0,-1,1,0,1,0)),(-10,(0,0,-1,0,-1,0)),(11,(0,0,-1,0,0,-1)),(1206,(0,0,-1,0,0,0)),(11,(0,0,-1,0,0,1)),(1,(0,0,0,-1,-1,0)),(1,(0,0,0,-1,0,-1)),(53,(0,0,0,-1,0,0)),(54,(0,0,0,0,-1,0))]
def typedRow10 : LPoly := [(1569,(0,0,0,0,0,-1)),(45700,(0,0,0,0,0,0)),(1569,(0,0,0,0,0,1)),(54,(0,0,0,0,1,0)),(53,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(1,(0,0,0,1,1,0)),(11,(0,0,1,0,0,-1)),(1206,(0,0,1,0,0,0)),(11,(0,0,1,0,0,1)),(-10,(0,0,1,0,1,0)),(73,(0,1,-1,0,-1,0)),(1,(0,1,0,-1,-1,0)),(11,(0,1,0,0,-1,-1)),(1055,(0,1,0,0,-1,0)),(11,(0,1,0,0,-1,1)),(9,(0,1,0,0,0,-1)),(851,(0,1,0,0,0,0)),(9,(0,1,0,0,0,1)),(-8,(0,1,0,1,0,0))]
def typedRow11 : LPoly := [(63,(0,1,1,0,0,0)),(1,(1,-1,-1,-1,0,0)),(1,(1,-1,0,-1,0,-1)),(38,(1,-1,0,-1,0,0)),(10,(1,-1,0,0,1,0)),(1,(1,0,-1,-1,-1,0)),(8,(1,0,-1,-1,0,0)),(10,(1,0,-1,0,0,0)),(-7,(1,0,0,-1,-1,0)),(63,(1,0,0,-1,0,-1)),(640,(1,0,0,-1,0,0)),(12,(1,0,0,0,0,-1)),(1250,(1,0,0,0,0,0)),(12,(1,0,0,0,0,1)),(1,(1,0,0,0,1,0)),(8,(1,0,1,-1,0,0)),(10,(1,0,1,0,0,0)),(1,(1,1,-1,-1,-1,0)),(1,(1,1,0,-1,-1,-1)),(46,(1,1,0,-1,-1,0))]
def typedRow12 : LPoly := [(10,(1,1,0,0,-1,0)),(64,(1,1,0,0,0,0)),(1,(1,1,1,0,0,0))]
def SixGap22Row7 : LPoly := ((typedRow8++typedRow9)++(typedRow10++(typedRow11++typedRow12)))
def typedRow13 : Residual := [(3138,(0,0,0,0,0,-1)),(22,(0,1,0,0,-1,1)),(2110,(0,1,0,0,-1,0)),(22,(0,1,0,0,-1,-1)),(1248,(1,0,0,-1,0,0)),(126,(1,0,0,-1,0,-1)),(64,(1,1,0,-1,-1,0)),(2,(1,1,0,-1,-1,-1)),(16,(-1,0,-1,1,0,0)),(22,(0,0,-1,0,0,1)),(2412,(0,0,-1,0,0,0)),(22,(0,0,-1,0,0,-1)),(106,(0,1,-1,0,-1,0)),(16,(1,0,-1,-1,0,0)),(2,(1,1,-1,-1,-1,0)),(18,(0,-1,0,0,0,1)),(1634,(0,-1,0,0,0,0)),(18,(0,-1,0,0,0,-1)),(108,(0,0,0,0,-1,0)),(76,(1,-1,0,-1,0,0))]
def typedRow14 : Residual := [(2,(1,-1,0,-1,0,-1)),(126,(0,-1,-1,0,0,0)),(2,(1,-1,-1,-1,0,0)),(2,(1,0,-1,-1,-1,0)),(20,(-1,0,1,0,0,0)),(20,(-1,-1,0,0,1,0)),(24,(-1,0,0,0,0,1)),(2500,(-1,0,0,0,0,0)),(24,(-1,0,0,0,0,-1)),(20,(-1,1,0,0,-1,0)),(106,(0,0,0,-1,0,0)),(2,(0,0,0,-1,0,-1)),(2,(0,1,0,-1,-1,0)),(20,(-1,0,-1,0,0,0)),(96,(-1,-1,0,0,0,0)),(2,(-1,0,0,0,-1,0)),(2,(0,0,0,-1,-1,0)),(2,(-1,-1,-1,0,0,0))]
def SixGap22CertRow7 : CertRow := ([(14,(1,1,0,-1,-1,0),(0,-1,0,0,0,0)),(20,(0,1,-1,0,-1,0),(0,-1,0,0,0,0)),(16,(1,0,0,-1,0,0),(-1,-1,0,0,0,0))],(typedRow13++typedRow14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap22CompRow7 :
    normGapLP SixGap22Row7 = normGapLP (compLP SixGap22CertRow7.1 SixGap22CertRow7.2) := by decide +kernel

def typedRow15 : LPoly := [(9,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,0,0,-1)),(149,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,0,1)),(36,(-1,-1,0,0,1,0)),(91,(-1,-1,0,1,1,0)),(8,(-1,-1,0,1,1,1)),(1,(-1,-1,1,0,1,0)),(7,(-1,-1,1,1,1,0)),(-1,(-1,0,-1,0,-1,0)),(33,(-1,0,-1,0,0,0)),(23,(-1,0,-1,1,0,0)),(1,(-1,0,-1,1,0,1)),(8,(-1,0,0,0,-1,0)),(50,(-1,0,0,0,0,-1)),(1504,(-1,0,0,0,0,0)),(50,(-1,0,0,0,0,1)),(663,(-1,0,0,1,0,0)),(142,(-1,0,0,1,0,1)),(-17,(-1,0,0,1,1,0))]
def typedRow16 : LPoly := [(-1,(-1,0,0,1,1,1)),(33,(-1,0,1,0,0,0)),(23,(-1,0,1,1,0,0)),(1,(-1,0,1,1,0,1)),(6,(-1,0,1,1,1,0)),(1,(-1,1,-1,0,-1,0)),(36,(-1,1,0,0,-1,0)),(68,(-1,1,0,1,0,0)),(7,(-1,1,0,1,0,1)),(6,(-1,1,1,1,0,0)),(-1,(0,-1,-1,-1,0,0)),(1,(0,-1,-1,0,0,-1)),(143,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1)),(-1,(0,-1,0,-1,0,-1)),(-22,(0,-1,0,-1,0,0)),(29,(0,-1,0,0,0,-1)),(963,(0,-1,0,0,0,0)),(29,(0,-1,0,0,0,1)),(43,(0,-1,0,0,1,-1))]
def typedRow17 : LPoly := [(1247,(0,-1,0,0,1,0)),(43,(0,-1,0,0,1,1)),(7,(0,-1,0,1,1,0)),(1,(0,-1,1,0,1,-1)),(176,(0,-1,1,0,1,0)),(1,(0,-1,1,0,1,1)),(-1,(0,0,-1,-1,-1,0)),(1,(0,0,-1,-1,0,0)),(-34,(0,0,-1,0,-1,0)),(42,(0,0,-1,0,0,-1)),(1426,(0,0,-1,0,0,0)),(42,(0,0,-1,0,0,1)),(1,(0,0,-1,1,0,0)),(6,(0,0,0,-1,-1,0)),(9,(0,0,0,-1,0,-1)),(107,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,-1)),(114,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1)),(2031,(0,0,0,0,0,-1))]
def typedRow18 : LPoly := [(29751,(0,0,0,0,0,0)),(2031,(0,0,0,0,0,1)),(1,(0,0,0,0,1,-1)),(114,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(107,(0,0,0,1,0,0)),(9,(0,0,0,1,0,1)),(6,(0,0,0,1,1,0)),(1,(0,0,1,-1,0,0)),(42,(0,0,1,0,0,-1)),(1426,(0,0,1,0,0,0)),(42,(0,0,1,0,0,1)),(-34,(0,0,1,0,1,0)),(1,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(1,(0,1,-1,0,-1,-1)),(176,(0,1,-1,0,-1,0)),(1,(0,1,-1,0,-1,1)),(7,(0,1,0,-1,-1,0)),(43,(0,1,0,0,-1,-1))]
def typedRow19 : LPoly := [(1247,(0,1,0,0,-1,0)),(43,(0,1,0,0,-1,1)),(29,(0,1,0,0,0,-1)),(963,(0,1,0,0,0,0)),(29,(0,1,0,0,0,1)),(-22,(0,1,0,1,0,0)),(-1,(0,1,0,1,0,1)),(1,(0,1,1,0,0,-1)),(143,(0,1,1,0,0,0)),(1,(0,1,1,0,0,1)),(-1,(0,1,1,1,0,0)),(6,(1,-1,-1,-1,0,0)),(7,(1,-1,0,-1,0,-1)),(68,(1,-1,0,-1,0,0)),(36,(1,-1,0,0,1,0)),(1,(1,-1,1,0,1,0)),(6,(1,0,-1,-1,-1,0)),(1,(1,0,-1,-1,0,-1)),(23,(1,0,-1,-1,0,0)),(33,(1,0,-1,0,0,0))]
def typedRow20 : LPoly := [(-1,(1,0,0,-1,-1,-1)),(-17,(1,0,0,-1,-1,0)),(142,(1,0,0,-1,0,-1)),(663,(1,0,0,-1,0,0)),(50,(1,0,0,0,0,-1)),(1504,(1,0,0,0,0,0)),(50,(1,0,0,0,0,1)),(8,(1,0,0,0,1,0)),(1,(1,0,1,-1,0,-1)),(23,(1,0,1,-1,0,0)),(33,(1,0,1,0,0,0)),(-1,(1,0,1,0,1,0)),(7,(1,1,-1,-1,-1,0)),(1,(1,1,-1,0,-1,0)),(8,(1,1,0,-1,-1,-1)),(91,(1,1,0,-1,-1,0)),(36,(1,1,0,0,-1,0)),(1,(1,1,0,0,0,-1)),(149,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1))]
def typedRow21 : LPoly := [(9,(1,1,1,0,0,0))]
def SixGap22Row8 : LPoly := ((typedRow15++(typedRow16++typedRow17))++((typedRow18++typedRow19)++(typedRow20++typedRow21)))
def typedRow22 : Residual := [(4062,(0,0,0,0,0,-1)),(86,(0,1,0,0,-1,1)),(2494,(0,1,0,0,-1,0)),(86,(0,1,0,0,-1,-1)),(1238,(1,0,0,-1,0,0)),(280,(1,0,0,-1,0,-1)),(110,(1,1,0,-1,-1,0)),(16,(1,1,0,-1,-1,-1)),(2,(-1,0,-1,1,0,1)),(46,(-1,0,-1,1,0,0)),(84,(0,0,-1,0,0,1)),(2852,(0,0,-1,0,0,0)),(84,(0,0,-1,0,0,-1)),(2,(0,1,-1,0,-1,1)),(216,(0,1,-1,0,-1,0)),(2,(0,1,-1,0,-1,-1)),(42,(1,0,-1,-1,0,0)),(2,(1,0,-1,-1,0,-1)),(10,(1,1,-1,-1,-1,0)),(58,(0,-1,0,0,0,1))]
def typedRow23 : Residual := [(1722,(0,-1,0,0,0,0)),(54,(0,-1,0,0,0,-1)),(2,(0,0,0,0,-1,1)),(228,(0,0,0,0,-1,0)),(2,(0,0,0,0,-1,-1)),(136,(1,-1,0,-1,0,0)),(14,(1,-1,0,-1,0,-1)),(2,(0,-1,-1,0,0,1)),(282,(0,-1,-1,0,0,0)),(2,(0,-1,-1,0,0,-1)),(12,(1,-1,-1,-1,0,0)),(12,(1,0,-1,-1,-1,0)),(2,(-1,-1,1,0,1,0)),(66,(-1,0,1,0,0,0)),(2,(0,0,1,-1,0,0)),(72,(-1,-1,0,0,1,0)),(100,(-1,0,0,0,0,1)),(3008,(-1,0,0,0,0,0)),(100,(-1,0,0,0,0,-1)),(68,(-1,1,0,0,-1,0))]
def typedRow24 : Residual := [(214,(0,0,0,-1,0,0)),(18,(0,0,0,-1,0,-1)),(14,(0,1,0,-1,-1,0)),(66,(-1,0,-1,0,0,0)),(2,(-1,1,-1,0,-1,0)),(2,(0,0,-1,-1,0,0)),(2,(-1,-1,0,0,0,1)),(198,(-1,-1,0,0,0,0)),(2,(-1,-1,0,0,0,-1)),(16,(-1,0,0,0,-1,0)),(12,(0,0,0,-1,-1,0)),(18,(-1,-1,-1,0,0,0))]
def SixGap22CertRow8 : CertRow := ([(34,(1,1,0,-1,-1,0),(0,-1,0,0,0,0)),(2,(1,1,0,-1,-1,0),(0,-1,0,0,0,-1)),(68,(0,1,-1,0,-1,0),(0,-1,0,0,0,0)),(44,(1,0,0,-1,0,0),(-1,-1,0,0,0,0)),(2,(1,0,0,-1,0,-1),(-1,-1,0,0,0,0)),(2,(0,-1,-1,0,0,0),(-1,1,0,0,-1,0)),(2,(1,0,-1,-1,0,0),(-1,-1,0,0,0,0)),(2,(1,1,-1,-1,-1,0),(-1,-1,0,0,0,0))],(typedRow22++(typedRow23++typedRow24)))
def typedRow25 : LPoly := [(9,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,0,0,-1)),(149,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,0,1)),(36,(-1,-1,0,0,1,0)),(91,(-1,-1,0,1,1,0)),(8,(-1,-1,0,1,1,1)),(1,(-1,-1,1,0,1,0)),(7,(-1,-1,1,1,1,0)),(-1,(-1,0,-1,0,-1,0)),(33,(-1,0,-1,0,0,0)),(23,(-1,0,-1,1,0,0)),(1,(-1,0,-1,1,0,1)),(8,(-1,0,0,0,-1,0)),(50,(-1,0,0,0,0,-1)),(1504,(-1,0,0,0,0,0)),(50,(-1,0,0,0,0,1)),(663,(-1,0,0,1,0,0)),(142,(-1,0,0,1,0,1)),(-17,(-1,0,0,1,1,0))]
def typedRow26 : LPoly := [(-1,(-1,0,0,1,1,1)),(33,(-1,0,1,0,0,0)),(23,(-1,0,1,1,0,0)),(1,(-1,0,1,1,0,1)),(6,(-1,0,1,1,1,0)),(1,(-1,1,-1,0,-1,0)),(36,(-1,1,0,0,-1,0)),(68,(-1,1,0,1,0,0)),(7,(-1,1,0,1,0,1)),(6,(-1,1,1,1,0,0))]
def SixPartition22R8PLLRaw : LPoly := (typedRow25++typedRow26)
def typedRow27 : LPoly := [(6,(1,-1,-1,-1,0,0)),(7,(1,-1,0,-1,0,-1)),(68,(1,-1,0,-1,0,0)),(36,(1,-1,0,0,1,0)),(1,(1,-1,1,0,1,0)),(6,(1,0,-1,-1,-1,0)),(1,(1,0,-1,-1,0,-1)),(23,(1,0,-1,-1,0,0)),(33,(1,0,-1,0,0,0)),(-1,(1,0,0,-1,-1,-1)),(-17,(1,0,0,-1,-1,0)),(142,(1,0,0,-1,0,-1)),(663,(1,0,0,-1,0,0)),(50,(1,0,0,0,0,-1)),(1504,(1,0,0,0,0,0)),(50,(1,0,0,0,0,1)),(8,(1,0,0,0,1,0)),(1,(1,0,1,-1,0,-1)),(23,(1,0,1,-1,0,0)),(33,(1,0,1,0,0,0))]
def typedRow28 : LPoly := [(-1,(1,0,1,0,1,0)),(7,(1,1,-1,-1,-1,0)),(1,(1,1,-1,0,-1,0)),(8,(1,1,0,-1,-1,-1)),(91,(1,1,0,-1,-1,0)),(36,(1,1,0,0,-1,0)),(1,(1,1,0,0,0,-1)),(149,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(9,(1,1,1,0,0,0))]
def SixPartition22R8PLLVal : LPoly := (typedRow27++typedRow28)

def typedRow29 : LPoly := [(-1,(0,-1,-1,-1,0,0)),(1,(0,-1,-1,0,0,-1)),(143,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1)),(-1,(0,-1,0,-1,0,-1)),(-22,(0,-1,0,-1,0,0)),(29,(0,-1,0,0,0,-1)),(963,(0,-1,0,0,0,0)),(29,(0,-1,0,0,0,1)),(43,(0,-1,0,0,1,-1)),(1247,(0,-1,0,0,1,0)),(43,(0,-1,0,0,1,1)),(7,(0,-1,0,1,1,0)),(1,(0,-1,1,0,1,-1)),(176,(0,-1,1,0,1,0)),(1,(0,-1,1,0,1,1)),(-1,(0,0,-1,-1,-1,0)),(1,(0,0,-1,-1,0,0)),(-34,(0,0,-1,0,-1,0)),(42,(0,0,-1,0,0,-1))]
def typedRow30 : LPoly := [(1426,(0,0,-1,0,0,0)),(42,(0,0,-1,0,0,1)),(1,(0,0,-1,1,0,0)),(6,(0,0,0,-1,-1,0)),(9,(0,0,0,-1,0,-1)),(107,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,-1)),(114,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1)),(2031,(0,0,0,0,0,-1))]
def SixPartition22R8PLRRaw : LPoly := (typedRow29++typedRow30)
def typedRow31 : LPoly := [(2031,(0,0,0,0,0,1)),(1,(0,0,0,0,1,-1)),(114,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(107,(0,0,0,1,0,0)),(9,(0,0,0,1,0,1)),(6,(0,0,0,1,1,0)),(1,(0,0,1,-1,0,0)),(42,(0,0,1,0,0,-1)),(1426,(0,0,1,0,0,0)),(42,(0,0,1,0,0,1)),(-34,(0,0,1,0,1,0)),(1,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(1,(0,1,-1,0,-1,-1)),(176,(0,1,-1,0,-1,0)),(1,(0,1,-1,0,-1,1)),(7,(0,1,0,-1,-1,0)),(43,(0,1,0,0,-1,-1)),(1247,(0,1,0,0,-1,0))]
def typedRow32 : LPoly := [(43,(0,1,0,0,-1,1)),(29,(0,1,0,0,0,-1)),(963,(0,1,0,0,0,0)),(29,(0,1,0,0,0,1)),(-22,(0,1,0,1,0,0)),(-1,(0,1,0,1,0,1)),(1,(0,1,1,0,0,-1)),(143,(0,1,1,0,0,0)),(1,(0,1,1,0,0,1)),(-1,(0,1,1,1,0,0))]
def SixPartition22R8PLRVal : LPoly := (typedRow31++typedRow32)

def SixPartition22R8PLRaw : LPoly := SixPartition22R8PLLRaw++SixPartition22R8PLRRaw
def typedRow33 : LPoly := [(2031,(0,0,0,0,0,1)),(1,(0,0,0,0,1,-1)),(114,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(107,(0,0,0,1,0,0)),(9,(0,0,0,1,0,1)),(6,(0,0,0,1,1,0)),(1,(0,0,1,-1,0,0)),(42,(0,0,1,0,0,-1)),(1426,(0,0,1,0,0,0)),(42,(0,0,1,0,0,1)),(-34,(0,0,1,0,1,0)),(1,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(1,(0,1,-1,0,-1,-1)),(176,(0,1,-1,0,-1,0)),(1,(0,1,-1,0,-1,1)),(7,(0,1,0,-1,-1,0)),(43,(0,1,0,0,-1,-1)),(1247,(0,1,0,0,-1,0))]
def typedRow34 : LPoly := [(43,(0,1,0,0,-1,1)),(29,(0,1,0,0,0,-1)),(963,(0,1,0,0,0,0)),(29,(0,1,0,0,0,1)),(-22,(0,1,0,1,0,0)),(-1,(0,1,0,1,0,1)),(1,(0,1,1,0,0,-1)),(143,(0,1,1,0,0,0)),(1,(0,1,1,0,0,1)),(-1,(0,1,1,1,0,0)),(6,(1,-1,-1,-1,0,0)),(7,(1,-1,0,-1,0,-1)),(68,(1,-1,0,-1,0,0)),(36,(1,-1,0,0,1,0)),(1,(1,-1,1,0,1,0)),(6,(1,0,-1,-1,-1,0)),(1,(1,0,-1,-1,0,-1)),(23,(1,0,-1,-1,0,0)),(33,(1,0,-1,0,0,0)),(-1,(1,0,0,-1,-1,-1))]
def typedRow35 : LPoly := [(-17,(1,0,0,-1,-1,0)),(142,(1,0,0,-1,0,-1)),(663,(1,0,0,-1,0,0)),(50,(1,0,0,0,0,-1)),(1504,(1,0,0,0,0,0)),(50,(1,0,0,0,0,1)),(8,(1,0,0,0,1,0)),(1,(1,0,1,-1,0,-1)),(23,(1,0,1,-1,0,0)),(33,(1,0,1,0,0,0)),(-1,(1,0,1,0,1,0)),(7,(1,1,-1,-1,-1,0)),(1,(1,1,-1,0,-1,0)),(8,(1,1,0,-1,-1,-1)),(91,(1,1,0,-1,-1,0)),(36,(1,1,0,0,-1,0)),(1,(1,1,0,0,0,-1)),(149,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(9,(1,1,1,0,0,0))]
def SixPartition22R8PLVal : LPoly := (typedRow33++(typedRow34++typedRow35))

def typedRow36 : LPoly := [(29751,(0,0,0,0,0,0)),(2031,(0,0,0,0,0,1)),(1,(0,0,0,0,1,-1)),(114,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(107,(0,0,0,1,0,0)),(9,(0,0,0,1,0,1)),(6,(0,0,0,1,1,0)),(1,(0,0,1,-1,0,0)),(42,(0,0,1,0,0,-1)),(1426,(0,0,1,0,0,0)),(42,(0,0,1,0,0,1)),(-34,(0,0,1,0,1,0)),(1,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(1,(0,1,-1,0,-1,-1)),(176,(0,1,-1,0,-1,0)),(1,(0,1,-1,0,-1,1)),(7,(0,1,0,-1,-1,0)),(43,(0,1,0,0,-1,-1))]
def typedRow37 : LPoly := [(1247,(0,1,0,0,-1,0)),(43,(0,1,0,0,-1,1)),(29,(0,1,0,0,0,-1)),(963,(0,1,0,0,0,0)),(29,(0,1,0,0,0,1)),(-22,(0,1,0,1,0,0)),(-1,(0,1,0,1,0,1)),(1,(0,1,1,0,0,-1)),(143,(0,1,1,0,0,0)),(1,(0,1,1,0,0,1))]
def SixPartition22R8PRLRaw : LPoly := (typedRow36++typedRow37)
def typedRow38 : LPoly := [(2031,(0,0,0,0,0,1)),(1,(0,0,0,0,1,-1)),(114,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(107,(0,0,0,1,0,0)),(9,(0,0,0,1,0,1)),(6,(0,0,0,1,1,0)),(1,(0,0,1,-1,0,0)),(42,(0,0,1,0,0,-1)),(1426,(0,0,1,0,0,0)),(42,(0,0,1,0,0,1)),(-34,(0,0,1,0,1,0)),(1,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(1,(0,1,-1,0,-1,-1)),(176,(0,1,-1,0,-1,0)),(1,(0,1,-1,0,-1,1)),(7,(0,1,0,-1,-1,0)),(43,(0,1,0,0,-1,-1)),(1247,(0,1,0,0,-1,0))]
def typedRow39 : LPoly := [(43,(0,1,0,0,-1,1)),(29,(0,1,0,0,0,-1)),(963,(0,1,0,0,0,0)),(29,(0,1,0,0,0,1)),(-22,(0,1,0,1,0,0)),(-1,(0,1,0,1,0,1)),(1,(0,1,1,0,0,-1)),(143,(0,1,1,0,0,0)),(1,(0,1,1,0,0,1))]
def SixPartition22R8PRLVal : LPoly := (typedRow38++typedRow39)

def typedRow40 : LPoly := [(-1,(0,1,1,1,0,0)),(6,(1,-1,-1,-1,0,0)),(7,(1,-1,0,-1,0,-1)),(68,(1,-1,0,-1,0,0)),(36,(1,-1,0,0,1,0)),(1,(1,-1,1,0,1,0)),(6,(1,0,-1,-1,-1,0)),(1,(1,0,-1,-1,0,-1)),(23,(1,0,-1,-1,0,0)),(33,(1,0,-1,0,0,0)),(-1,(1,0,0,-1,-1,-1)),(-17,(1,0,0,-1,-1,0)),(142,(1,0,0,-1,0,-1)),(663,(1,0,0,-1,0,0)),(50,(1,0,0,0,0,-1)),(1504,(1,0,0,0,0,0)),(50,(1,0,0,0,0,1)),(8,(1,0,0,0,1,0)),(1,(1,0,1,-1,0,-1)),(23,(1,0,1,-1,0,0))]
def typedRow41 : LPoly := [(33,(1,0,1,0,0,0)),(-1,(1,0,1,0,1,0)),(7,(1,1,-1,-1,-1,0)),(1,(1,1,-1,0,-1,0)),(8,(1,1,0,-1,-1,-1)),(91,(1,1,0,-1,-1,0)),(36,(1,1,0,0,-1,0)),(1,(1,1,0,0,0,-1)),(149,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(9,(1,1,1,0,0,0))]
def SixPartition22R8PRRRaw : LPoly := (typedRow40++typedRow41)
def typedRow42 : LPoly := [(-1,(0,1,1,1,0,0)),(6,(1,-1,-1,-1,0,0)),(7,(1,-1,0,-1,0,-1)),(68,(1,-1,0,-1,0,0)),(36,(1,-1,0,0,1,0)),(1,(1,-1,1,0,1,0)),(6,(1,0,-1,-1,-1,0)),(1,(1,0,-1,-1,0,-1)),(23,(1,0,-1,-1,0,0)),(33,(1,0,-1,0,0,0)),(-1,(1,0,0,-1,-1,-1)),(-17,(1,0,0,-1,-1,0)),(142,(1,0,0,-1,0,-1)),(663,(1,0,0,-1,0,0)),(50,(1,0,0,0,0,-1)),(1504,(1,0,0,0,0,0)),(50,(1,0,0,0,0,1)),(8,(1,0,0,0,1,0)),(1,(1,0,1,-1,0,-1)),(23,(1,0,1,-1,0,0))]
def typedRow43 : LPoly := [(33,(1,0,1,0,0,0)),(-1,(1,0,1,0,1,0)),(7,(1,1,-1,-1,-1,0)),(1,(1,1,-1,0,-1,0)),(8,(1,1,0,-1,-1,-1)),(91,(1,1,0,-1,-1,0)),(36,(1,1,0,0,-1,0)),(1,(1,1,0,0,0,-1)),(149,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(9,(1,1,1,0,0,0))]
def SixPartition22R8PRRVal : LPoly := (typedRow42++typedRow43)

def SixPartition22R8PRRaw : LPoly := SixPartition22R8PRLRaw++SixPartition22R8PRRRaw
def typedRow44 : LPoly := [(2031,(0,0,0,0,0,1)),(1,(0,0,0,0,1,-1)),(114,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(107,(0,0,0,1,0,0)),(9,(0,0,0,1,0,1)),(6,(0,0,0,1,1,0)),(1,(0,0,1,-1,0,0)),(42,(0,0,1,0,0,-1)),(1426,(0,0,1,0,0,0)),(42,(0,0,1,0,0,1)),(-34,(0,0,1,0,1,0)),(1,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(1,(0,1,-1,0,-1,-1)),(176,(0,1,-1,0,-1,0)),(1,(0,1,-1,0,-1,1)),(7,(0,1,0,-1,-1,0)),(43,(0,1,0,0,-1,-1)),(1247,(0,1,0,0,-1,0))]
def typedRow45 : LPoly := [(43,(0,1,0,0,-1,1)),(29,(0,1,0,0,0,-1)),(963,(0,1,0,0,0,0)),(29,(0,1,0,0,0,1)),(-22,(0,1,0,1,0,0)),(-1,(0,1,0,1,0,1)),(1,(0,1,1,0,0,-1)),(143,(0,1,1,0,0,0)),(1,(0,1,1,0,0,1)),(-1,(0,1,1,1,0,0)),(6,(1,-1,-1,-1,0,0)),(7,(1,-1,0,-1,0,-1)),(68,(1,-1,0,-1,0,0)),(36,(1,-1,0,0,1,0)),(1,(1,-1,1,0,1,0)),(6,(1,0,-1,-1,-1,0)),(1,(1,0,-1,-1,0,-1)),(23,(1,0,-1,-1,0,0)),(33,(1,0,-1,0,0,0)),(-1,(1,0,0,-1,-1,-1))]
def typedRow46 : LPoly := [(-17,(1,0,0,-1,-1,0)),(142,(1,0,0,-1,0,-1)),(663,(1,0,0,-1,0,0)),(50,(1,0,0,0,0,-1)),(1504,(1,0,0,0,0,0)),(50,(1,0,0,0,0,1)),(8,(1,0,0,0,1,0)),(1,(1,0,1,-1,0,-1)),(23,(1,0,1,-1,0,0)),(33,(1,0,1,0,0,0)),(-1,(1,0,1,0,1,0)),(7,(1,1,-1,-1,-1,0)),(1,(1,1,-1,0,-1,0)),(8,(1,1,0,-1,-1,-1)),(91,(1,1,0,-1,-1,0)),(36,(1,1,0,0,-1,0)),(1,(1,1,0,0,0,-1)),(149,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(9,(1,1,1,0,0,0))]
def SixPartition22R8PRVal : LPoly := (typedRow44++(typedRow45++typedRow46))

def SixPartition22R8PRaw : LPoly := SixPartition22R8PLRaw++SixPartition22R8PRRaw
def typedRow47 : LPoly := [(4062,(0,0,0,0,0,1)),(2,(0,0,0,0,1,-1)),(228,(0,0,0,0,1,0)),(2,(0,0,0,0,1,1)),(214,(0,0,0,1,0,0)),(18,(0,0,0,1,0,1)),(12,(0,0,0,1,1,0)),(2,(0,0,1,-1,0,0)),(84,(0,0,1,0,0,-1)),(2852,(0,0,1,0,0,0)),(84,(0,0,1,0,0,1)),(-68,(0,0,1,0,1,0)),(2,(0,0,1,1,0,0)),(-2,(0,0,1,1,1,0)),(2,(0,1,-1,0,-1,-1)),(352,(0,1,-1,0,-1,0)),(2,(0,1,-1,0,-1,1)),(14,(0,1,0,-1,-1,0)),(86,(0,1,0,0,-1,-1)),(2494,(0,1,0,0,-1,0))]
def typedRow48 : LPoly := [(86,(0,1,0,0,-1,1)),(58,(0,1,0,0,0,-1)),(1926,(0,1,0,0,0,0)),(58,(0,1,0,0,0,1)),(-44,(0,1,0,1,0,0)),(-2,(0,1,0,1,0,1)),(2,(0,1,1,0,0,-1)),(286,(0,1,1,0,0,0)),(2,(0,1,1,0,0,1)),(-2,(0,1,1,1,0,0)),(12,(1,-1,-1,-1,0,0)),(14,(1,-1,0,-1,0,-1)),(136,(1,-1,0,-1,0,0)),(72,(1,-1,0,0,1,0)),(2,(1,-1,1,0,1,0)),(12,(1,0,-1,-1,-1,0)),(2,(1,0,-1,-1,0,-1)),(46,(1,0,-1,-1,0,0)),(66,(1,0,-1,0,0,0)),(-2,(1,0,0,-1,-1,-1))]
def typedRow49 : LPoly := [(-34,(1,0,0,-1,-1,0)),(284,(1,0,0,-1,0,-1)),(1326,(1,0,0,-1,0,0)),(100,(1,0,0,0,0,-1)),(3008,(1,0,0,0,0,0)),(100,(1,0,0,0,0,1)),(16,(1,0,0,0,1,0)),(2,(1,0,1,-1,0,-1)),(46,(1,0,1,-1,0,0)),(66,(1,0,1,0,0,0)),(-2,(1,0,1,0,1,0)),(14,(1,1,-1,-1,-1,0)),(2,(1,1,-1,0,-1,0)),(16,(1,1,0,-1,-1,-1)),(182,(1,1,0,-1,-1,0)),(72,(1,1,0,0,-1,0)),(2,(1,1,0,0,0,-1)),(298,(1,1,0,0,0,0)),(2,(1,1,0,0,0,1)),(18,(1,1,1,0,0,0))]
def SixPartition22R8PVal : LPoly := (typedRow47++(typedRow48++typedRow49))

def SixPartition22R8QLLRaw : LPoly := [(68,(1,1,0,-1,-1,0)),(68,(0,-1,0,0,0,0)),(-34,(1,0,0,-1,-1,0)),(4,(1,1,0,-1,-1,0)),(4,(0,-1,0,0,0,-1)),(-2,(1,0,0,-1,-1,-1)),(136,(0,1,-1,0,-1,0)),(136,(0,-1,0,0,0,0)),(-68,(0,0,-1,0,-1,0)),(88,(1,0,0,-1,0,0)),(88,(-1,-1,0,0,0,0)),(-44,(0,-1,0,-1,0,0)),(4,(1,0,0,-1,0,-1)),(4,(-1,-1,0,0,0,0)),(-2,(0,-1,0,-1,0,-1)),(4,(0,-1,-1,0,0,0)),(4,(-1,1,0,0,-1,0)),(-2,(-1,0,-1,0,-1,0)),(4,(1,0,-1,-1,0,0))]
def SixPartition22R8QLLVal : LPoly := [(-68,(0,0,1,0,1,0)),(136,(0,1,-1,0,-1,0)),(204,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-44,(0,1,0,1,0,0)),(-2,(0,1,0,1,0,1)),(4,(0,1,1,0,0,0)),(4,(1,-1,0,0,1,0)),(4,(1,0,-1,-1,0,0)),(-2,(1,0,0,-1,-1,-1)),(-34,(1,0,0,-1,-1,0)),(4,(1,0,0,-1,0,-1)),(88,(1,0,0,-1,0,0)),(-2,(1,0,1,0,1,0)),(72,(1,1,0,-1,-1,0)),(92,(1,1,0,0,0,0))]

def SixPartition22R8QLRRaw : LPoly := [(4,(-1,-1,0,0,0,0)),(-2,(0,-1,-1,-1,0,0)),(4,(1,1,-1,-1,-1,0)),(4,(-1,-1,0,0,0,0)),(-2,(0,0,-1,-1,-1,0)),(4062,(0,0,0,0,0,-1)),(86,(0,1,0,0,-1,1)),(2494,(0,1,0,0,-1,0)),(86,(0,1,0,0,-1,-1)),(1238,(1,0,0,-1,0,0)),(280,(1,0,0,-1,0,-1)),(110,(1,1,0,-1,-1,0)),(16,(1,1,0,-1,-1,-1)),(2,(-1,0,-1,1,0,1)),(46,(-1,0,-1,1,0,0)),(84,(0,0,-1,0,0,1)),(2852,(0,0,-1,0,0,0)),(84,(0,0,-1,0,0,-1)),(2,(0,1,-1,0,-1,1))]
def SixPartition22R8QLRVal : LPoly := [(4062,(0,0,0,0,0,1)),(84,(0,0,1,0,0,-1)),(2852,(0,0,1,0,0,0)),(84,(0,0,1,0,0,1)),(-2,(0,0,1,1,1,0)),(2,(0,1,-1,0,-1,1)),(86,(0,1,0,0,-1,-1)),(2494,(0,1,0,0,-1,0)),(86,(0,1,0,0,-1,1)),(-2,(0,1,1,1,0,0)),(280,(1,0,0,-1,0,-1)),(1238,(1,0,0,-1,0,0)),(2,(1,0,1,-1,0,-1)),(46,(1,0,1,-1,0,0)),(4,(1,1,-1,-1,-1,0)),(16,(1,1,0,-1,-1,-1)),(110,(1,1,0,-1,-1,0)),(8,(1,1,0,0,0,0))]

def SixPartition22R8QLRaw : LPoly := SixPartition22R8QLLRaw++SixPartition22R8QLRRaw
def typedRow50 : LPoly := [(4062,(0,0,0,0,0,1)),(84,(0,0,1,0,0,-1)),(2852,(0,0,1,0,0,0)),(84,(0,0,1,0,0,1)),(-68,(0,0,1,0,1,0)),(-2,(0,0,1,1,1,0)),(136,(0,1,-1,0,-1,0)),(2,(0,1,-1,0,-1,1)),(86,(0,1,0,0,-1,-1)),(2494,(0,1,0,0,-1,0)),(86,(0,1,0,0,-1,1)),(204,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-44,(0,1,0,1,0,0)),(-2,(0,1,0,1,0,1)),(4,(0,1,1,0,0,0)),(-2,(0,1,1,1,0,0)),(4,(1,-1,0,0,1,0)),(4,(1,0,-1,-1,0,0)),(-2,(1,0,0,-1,-1,-1))]
def typedRow51 : LPoly := [(-34,(1,0,0,-1,-1,0)),(284,(1,0,0,-1,0,-1)),(1326,(1,0,0,-1,0,0)),(2,(1,0,1,-1,0,-1)),(46,(1,0,1,-1,0,0)),(-2,(1,0,1,0,1,0)),(4,(1,1,-1,-1,-1,0)),(16,(1,1,0,-1,-1,-1)),(182,(1,1,0,-1,-1,0)),(100,(1,1,0,0,0,0))]
def SixPartition22R8QLVal : LPoly := (typedRow50++typedRow51)

def SixPartition22R8QRLRaw : LPoly := [(216,(0,1,-1,0,-1,0)),(2,(0,1,-1,0,-1,-1)),(42,(1,0,-1,-1,0,0)),(2,(1,0,-1,-1,0,-1)),(10,(1,1,-1,-1,-1,0)),(58,(0,-1,0,0,0,1)),(1722,(0,-1,0,0,0,0)),(54,(0,-1,0,0,0,-1)),(2,(0,0,0,0,-1,1)),(228,(0,0,0,0,-1,0)),(2,(0,0,0,0,-1,-1)),(136,(1,-1,0,-1,0,0)),(14,(1,-1,0,-1,0,-1)),(2,(0,-1,-1,0,0,1)),(282,(0,-1,-1,0,0,0)),(2,(0,-1,-1,0,0,-1)),(12,(1,-1,-1,-1,0,0)),(12,(1,0,-1,-1,-1,0)),(2,(-1,-1,1,0,1,0))]
def SixPartition22R8QRLVal : LPoly := [(2,(0,0,0,0,1,-1)),(228,(0,0,0,0,1,0)),(2,(0,0,0,0,1,1)),(2,(0,1,-1,0,-1,-1)),(216,(0,1,-1,0,-1,0)),(58,(0,1,0,0,0,-1)),(1722,(0,1,0,0,0,0)),(54,(0,1,0,0,0,1)),(2,(0,1,1,0,0,-1)),(282,(0,1,1,0,0,0)),(2,(0,1,1,0,0,1)),(12,(1,-1,-1,-1,0,0)),(14,(1,-1,0,-1,0,-1)),(136,(1,-1,0,-1,0,0)),(12,(1,0,-1,-1,-1,0)),(2,(1,0,-1,-1,0,-1)),(42,(1,0,-1,-1,0,0)),(10,(1,1,-1,-1,-1,0)),(2,(1,1,-1,0,-1,0))]

def SixPartition22R8QRRRaw : LPoly := [(66,(-1,0,1,0,0,0)),(2,(0,0,1,-1,0,0)),(72,(-1,-1,0,0,1,0)),(100,(-1,0,0,0,0,1)),(3008,(-1,0,0,0,0,0)),(100,(-1,0,0,0,0,-1)),(68,(-1,1,0,0,-1,0)),(214,(0,0,0,-1,0,0)),(18,(0,0,0,-1,0,-1)),(14,(0,1,0,-1,-1,0)),(66,(-1,0,-1,0,0,0)),(2,(-1,1,-1,0,-1,0)),(2,(0,0,-1,-1,0,0)),(2,(-1,-1,0,0,0,1)),(198,(-1,-1,0,0,0,0)),(2,(-1,-1,0,0,0,-1)),(16,(-1,0,0,0,-1,0)),(12,(0,0,0,-1,-1,0)),(18,(-1,-1,-1,0,0,0))]
def SixPartition22R8QRRVal : LPoly := [(214,(0,0,0,1,0,0)),(18,(0,0,0,1,0,1)),(12,(0,0,0,1,1,0)),(2,(0,0,1,-1,0,0)),(2,(0,0,1,1,0,0)),(14,(0,1,0,-1,-1,0)),(68,(1,-1,0,0,1,0)),(2,(1,-1,1,0,1,0)),(66,(1,0,-1,0,0,0)),(100,(1,0,0,0,0,-1)),(3008,(1,0,0,0,0,0)),(100,(1,0,0,0,0,1)),(16,(1,0,0,0,1,0)),(66,(1,0,1,0,0,0)),(72,(1,1,0,0,-1,0)),(2,(1,1,0,0,0,-1)),(198,(1,1,0,0,0,0)),(2,(1,1,0,0,0,1)),(18,(1,1,1,0,0,0))]

def SixPartition22R8QRRaw : LPoly := SixPartition22R8QRLRaw++SixPartition22R8QRRRaw
def typedRow52 : LPoly := [(2,(0,0,0,0,1,-1)),(228,(0,0,0,0,1,0)),(2,(0,0,0,0,1,1)),(214,(0,0,0,1,0,0)),(18,(0,0,0,1,0,1)),(12,(0,0,0,1,1,0)),(2,(0,0,1,-1,0,0)),(2,(0,0,1,1,0,0)),(2,(0,1,-1,0,-1,-1)),(216,(0,1,-1,0,-1,0)),(14,(0,1,0,-1,-1,0)),(58,(0,1,0,0,0,-1)),(1722,(0,1,0,0,0,0)),(54,(0,1,0,0,0,1)),(2,(0,1,1,0,0,-1)),(282,(0,1,1,0,0,0)),(2,(0,1,1,0,0,1)),(12,(1,-1,-1,-1,0,0)),(14,(1,-1,0,-1,0,-1)),(136,(1,-1,0,-1,0,0))]
def typedRow53 : LPoly := [(68,(1,-1,0,0,1,0)),(2,(1,-1,1,0,1,0)),(12,(1,0,-1,-1,-1,0)),(2,(1,0,-1,-1,0,-1)),(42,(1,0,-1,-1,0,0)),(66,(1,0,-1,0,0,0)),(100,(1,0,0,0,0,-1)),(3008,(1,0,0,0,0,0)),(100,(1,0,0,0,0,1)),(16,(1,0,0,0,1,0)),(66,(1,0,1,0,0,0)),(10,(1,1,-1,-1,-1,0)),(2,(1,1,-1,0,-1,0)),(72,(1,1,0,0,-1,0)),(2,(1,1,0,0,0,-1)),(198,(1,1,0,0,0,0)),(2,(1,1,0,0,0,1)),(18,(1,1,1,0,0,0))]
def SixPartition22R8QRVal : LPoly := (typedRow52++typedRow53)

def SixPartition22R8QRaw : LPoly := SixPartition22R8QLRaw++SixPartition22R8QRRaw
def typedRow54 : LPoly := [(4062,(0,0,0,0,0,1)),(2,(0,0,0,0,1,-1)),(228,(0,0,0,0,1,0)),(2,(0,0,0,0,1,1)),(214,(0,0,0,1,0,0)),(18,(0,0,0,1,0,1)),(12,(0,0,0,1,1,0)),(2,(0,0,1,-1,0,0)),(84,(0,0,1,0,0,-1)),(2852,(0,0,1,0,0,0)),(84,(0,0,1,0,0,1)),(-68,(0,0,1,0,1,0)),(2,(0,0,1,1,0,0)),(-2,(0,0,1,1,1,0)),(2,(0,1,-1,0,-1,-1)),(352,(0,1,-1,0,-1,0)),(2,(0,1,-1,0,-1,1)),(14,(0,1,0,-1,-1,0)),(86,(0,1,0,0,-1,-1)),(2494,(0,1,0,0,-1,0))]
def typedRow55 : LPoly := [(86,(0,1,0,0,-1,1)),(58,(0,1,0,0,0,-1)),(1926,(0,1,0,0,0,0)),(58,(0,1,0,0,0,1)),(-44,(0,1,0,1,0,0)),(-2,(0,1,0,1,0,1)),(2,(0,1,1,0,0,-1)),(286,(0,1,1,0,0,0)),(2,(0,1,1,0,0,1)),(-2,(0,1,1,1,0,0)),(12,(1,-1,-1,-1,0,0)),(14,(1,-1,0,-1,0,-1)),(136,(1,-1,0,-1,0,0)),(72,(1,-1,0,0,1,0)),(2,(1,-1,1,0,1,0)),(12,(1,0,-1,-1,-1,0)),(2,(1,0,-1,-1,0,-1)),(46,(1,0,-1,-1,0,0)),(66,(1,0,-1,0,0,0)),(-2,(1,0,0,-1,-1,-1))]
def typedRow56 : LPoly := [(-34,(1,0,0,-1,-1,0)),(284,(1,0,0,-1,0,-1)),(1326,(1,0,0,-1,0,0)),(100,(1,0,0,0,0,-1)),(3008,(1,0,0,0,0,0)),(100,(1,0,0,0,0,1)),(16,(1,0,0,0,1,0)),(2,(1,0,1,-1,0,-1)),(46,(1,0,1,-1,0,0)),(66,(1,0,1,0,0,0)),(-2,(1,0,1,0,1,0)),(14,(1,1,-1,-1,-1,0)),(2,(1,1,-1,0,-1,0)),(16,(1,1,0,-1,-1,-1)),(182,(1,1,0,-1,-1,0)),(72,(1,1,0,0,-1,0)),(2,(1,1,0,0,0,-1)),(298,(1,1,0,0,0,0)),(2,(1,1,0,0,0,1)),(18,(1,1,1,0,0,0))]
def SixPartition22R8QVal : LPoly := (typedRow54++(typedRow55++typedRow56))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R8PLLEq : normGapFuel 119 SixPartition22R8PLLRaw = SixPartition22R8PLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R8PLREq : normGapFuel 119 SixPartition22R8PLRRaw = SixPartition22R8PLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R8PLEq : normGapFuel 120 SixPartition22R8PLRaw = SixPartition22R8PLVal := by
  change addLP (normGapFuel 119 SixPartition22R8PLLRaw) (normGapFuel 119 SixPartition22R8PLRRaw) = SixPartition22R8PLVal
  rw [SixPartition22R8PLLEq,SixPartition22R8PLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R8PRLEq : normGapFuel 119 SixPartition22R8PRLRaw = SixPartition22R8PRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R8PRREq : normGapFuel 119 SixPartition22R8PRRRaw = SixPartition22R8PRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R8PREq : normGapFuel 120 SixPartition22R8PRRaw = SixPartition22R8PRVal := by
  change addLP (normGapFuel 119 SixPartition22R8PRLRaw) (normGapFuel 119 SixPartition22R8PRRRaw) = SixPartition22R8PRVal
  rw [SixPartition22R8PRLEq,SixPartition22R8PRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R8PEq : normGapFuel 121 SixPartition22R8PRaw = SixPartition22R8PVal := by
  change addLP (normGapFuel 120 SixPartition22R8PLRaw) (normGapFuel 120 SixPartition22R8PRRaw) = SixPartition22R8PVal
  rw [SixPartition22R8PLEq,SixPartition22R8PREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R8QLLEq : normGapFuel 74 SixPartition22R8QLLRaw = SixPartition22R8QLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R8QLREq : normGapFuel 74 SixPartition22R8QLRRaw = SixPartition22R8QLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R8QLEq : normGapFuel 75 SixPartition22R8QLRaw = SixPartition22R8QLVal := by
  change addLP (normGapFuel 74 SixPartition22R8QLLRaw) (normGapFuel 74 SixPartition22R8QLRRaw) = SixPartition22R8QLVal
  rw [SixPartition22R8QLLEq,SixPartition22R8QLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R8QRLEq : normGapFuel 74 SixPartition22R8QRLRaw = SixPartition22R8QRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R8QRREq : normGapFuel 74 SixPartition22R8QRRRaw = SixPartition22R8QRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R8QREq : normGapFuel 75 SixPartition22R8QRRaw = SixPartition22R8QRVal := by
  change addLP (normGapFuel 74 SixPartition22R8QRLRaw) (normGapFuel 74 SixPartition22R8QRRRaw) = SixPartition22R8QRVal
  rw [SixPartition22R8QRLEq,SixPartition22R8QRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R8QEq : normGapFuel 76 SixPartition22R8QRaw = SixPartition22R8QVal := by
  change addLP (normGapFuel 75 SixPartition22R8QLRaw) (normGapFuel 75 SixPartition22R8QRRaw) = SixPartition22R8QVal
  rw [SixPartition22R8QLEq,SixPartition22R8QREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap22CompRow8 : normGapLP SixGap22Row8=normGapLP (compLP SixGap22CertRow8.1 SixGap22CertRow8.2) := by
  change normGapFuel 121 SixPartition22R8PRaw=normGapFuel 76 SixPartition22R8QRaw
  rw [SixPartition22R8PEq,SixPartition22R8QEq]
  rfl

def typedRow57 : LPoly := [(26,(-1,-1,-1,0,0,0)),(6,(-1,-1,0,0,0,-1)),(166,(-1,-1,0,0,0,0)),(6,(-1,-1,0,0,0,1)),(1,(-1,-1,0,0,1,-1)),(56,(-1,-1,0,0,1,0)),(1,(-1,-1,0,0,1,1)),(86,(-1,-1,0,1,1,0)),(21,(-1,-1,0,1,1,1)),(6,(-1,-1,1,0,1,0)),(16,(-1,-1,1,1,1,0)),(1,(-1,-1,1,1,1,1)),(-6,(-1,0,-1,0,-1,0)),(1,(-1,0,-1,0,0,-1)),(42,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,0,1)),(29,(-1,0,-1,1,0,0)),(5,(-1,0,-1,1,0,1)),(21,(-1,0,0,0,-1,0)),(87,(-1,0,0,0,0,-1))]
def typedRow58 : LPoly := [(931,(-1,0,0,0,0,0)),(87,(-1,0,0,0,0,1)),(364,(-1,0,0,1,0,0)),(151,(-1,0,0,1,0,1)),(-16,(-1,0,0,1,1,0)),(-4,(-1,0,0,1,1,1)),(1,(-1,0,1,0,0,-1)),(42,(-1,0,1,0,0,0)),(1,(-1,0,1,0,0,1)),(29,(-1,0,1,1,0,0)),(5,(-1,0,1,1,0,1)),(12,(-1,0,1,1,1,0)),(1,(-1,0,1,1,1,1)),(6,(-1,1,-1,0,-1,0)),(1,(-1,1,0,0,-1,-1)),(56,(-1,1,0,0,-1,0)),(1,(-1,1,0,0,-1,1)),(57,(-1,1,0,1,0,0)),(16,(-1,1,0,1,0,1)),(12,(-1,1,1,1,0,0))]
def typedRow59 : LPoly := [(1,(-1,1,1,1,0,1)),(-4,(0,-1,-1,-1,0,0)),(5,(0,-1,-1,0,0,-1)),(154,(0,-1,-1,0,0,0)),(5,(0,-1,-1,0,0,1)),(-5,(0,-1,0,-1,0,-1)),(-24,(0,-1,0,-1,0,0)),(40,(0,-1,0,0,0,-1)),(572,(0,-1,0,0,0,0)),(40,(0,-1,0,0,0,1)),(72,(0,-1,0,0,1,-1)),(767,(0,-1,0,0,1,0)),(72,(0,-1,0,0,1,1)),(16,(0,-1,0,1,1,0)),(1,(0,-1,0,1,1,1)),(7,(0,-1,1,0,1,-1)),(196,(0,-1,1,0,1,0)),(7,(0,-1,1,0,1,1)),(1,(0,-1,1,1,1,0)),(-5,(0,0,-1,-1,-1,0))]
def typedRow60 : LPoly := [(4,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,-1,-1)),(-46,(0,0,-1,0,-1,0)),(-1,(0,0,-1,0,-1,1)),(67,(0,0,-1,0,0,-1)),(872,(0,0,-1,0,0,0)),(67,(0,0,-1,0,0,1)),(4,(0,0,-1,1,0,0)),(1,(0,0,0,-1,-1,-1)),(12,(0,0,0,-1,-1,0)),(25,(0,0,0,-1,0,-1)),(99,(0,0,0,-1,0,0)),(5,(0,0,0,0,-1,-1)),(113,(0,0,0,0,-1,0)),(5,(0,0,0,0,-1,1)),(1363,(0,0,0,0,0,-1)),(10662,(0,0,0,0,0,0)),(1363,(0,0,0,0,0,1)),(5,(0,0,0,0,1,-1)),(113,(0,0,0,0,1,0))]
def typedRow61 : LPoly := [(5,(0,0,0,0,1,1)),(99,(0,0,0,1,0,0)),(25,(0,0,0,1,0,1)),(12,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(4,(0,0,1,-1,0,0)),(67,(0,0,1,0,0,-1)),(872,(0,0,1,0,0,0)),(67,(0,0,1,0,0,1)),(-1,(0,0,1,0,1,-1)),(-46,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(4,(0,0,1,1,0,0)),(-5,(0,0,1,1,1,0)),(1,(0,1,-1,-1,-1,0)),(7,(0,1,-1,0,-1,-1)),(196,(0,1,-1,0,-1,0)),(7,(0,1,-1,0,-1,1)),(1,(0,1,0,-1,-1,-1)),(16,(0,1,0,-1,-1,0))]
def typedRow62 : LPoly := [(72,(0,1,0,0,-1,-1)),(767,(0,1,0,0,-1,0)),(72,(0,1,0,0,-1,1)),(40,(0,1,0,0,0,-1)),(572,(0,1,0,0,0,0)),(40,(0,1,0,0,0,1)),(-24,(0,1,0,1,0,0)),(-5,(0,1,0,1,0,1)),(5,(0,1,1,0,0,-1)),(154,(0,1,1,0,0,0)),(5,(0,1,1,0,0,1)),(-4,(0,1,1,1,0,0)),(1,(1,-1,-1,-1,0,-1)),(12,(1,-1,-1,-1,0,0)),(16,(1,-1,0,-1,0,-1)),(57,(1,-1,0,-1,0,0)),(1,(1,-1,0,0,1,-1)),(56,(1,-1,0,0,1,0)),(1,(1,-1,0,0,1,1)),(6,(1,-1,1,0,1,0))]
def typedRow63 : LPoly := [(1,(1,0,-1,-1,-1,-1)),(12,(1,0,-1,-1,-1,0)),(5,(1,0,-1,-1,0,-1)),(29,(1,0,-1,-1,0,0)),(1,(1,0,-1,0,0,-1)),(42,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(-4,(1,0,0,-1,-1,-1)),(-16,(1,0,0,-1,-1,0)),(151,(1,0,0,-1,0,-1)),(364,(1,0,0,-1,0,0)),(87,(1,0,0,0,0,-1)),(931,(1,0,0,0,0,0)),(87,(1,0,0,0,0,1)),(21,(1,0,0,0,1,0)),(5,(1,0,1,-1,0,-1)),(29,(1,0,1,-1,0,0)),(1,(1,0,1,0,0,-1)),(42,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1))]
def typedRow64 : LPoly := [(-6,(1,0,1,0,1,0)),(1,(1,1,-1,-1,-1,-1)),(16,(1,1,-1,-1,-1,0)),(6,(1,1,-1,0,-1,0)),(21,(1,1,0,-1,-1,-1)),(86,(1,1,0,-1,-1,0)),(1,(1,1,0,0,-1,-1)),(56,(1,1,0,0,-1,0)),(1,(1,1,0,0,-1,1)),(6,(1,1,0,0,0,-1)),(166,(1,1,0,0,0,0)),(6,(1,1,0,0,0,1)),(26,(1,1,1,0,0,0))]
def SixGap22Row9 : LPoly := (((typedRow57++typedRow58)++(typedRow59++typedRow60))++((typedRow61++typedRow62)++(typedRow63++typedRow64)))
def typedRow65 : Residual := [(2726,(0,0,0,0,0,-1)),(144,(0,1,0,0,-1,1)),(1534,(0,1,0,0,-1,0)),(140,(0,1,0,0,-1,-1)),(728,(1,0,0,-1,0,0)),(266,(1,0,0,-1,0,-1)),(108,(1,1,0,-1,-1,0)),(42,(1,1,0,-1,-1,-1)),(10,(-1,0,-1,1,0,1)),(58,(-1,0,-1,1,0,0)),(130,(0,0,-1,0,0,1)),(1744,(0,0,-1,0,0,0)),(134,(0,0,-1,0,0,-1)),(14,(0,1,-1,0,-1,1)),(208,(0,1,-1,0,-1,0)),(14,(0,1,-1,0,-1,-1)),(42,(1,0,-1,-1,0,0)),(10,(1,0,-1,-1,0,-1)),(12,(1,1,-1,-1,-1,0)),(2,(1,1,-1,-1,-1,-1))]
def typedRow66 : Residual := [(80,(0,-1,0,0,0,1)),(800,(0,-1,0,0,0,0)),(80,(0,-1,0,0,0,-1)),(10,(0,0,0,0,-1,1)),(206,(0,0,0,0,-1,0)),(10,(0,0,0,0,-1,-1)),(114,(1,-1,0,-1,0,0)),(32,(1,-1,0,-1,0,-1)),(10,(0,-1,-1,0,0,1)),(280,(0,-1,-1,0,0,0)),(10,(0,-1,-1,0,0,-1)),(24,(1,-1,-1,-1,0,0)),(2,(1,-1,-1,-1,0,-1)),(24,(1,0,-1,-1,-1,0)),(2,(1,0,-1,-1,-1,-1)),(12,(-1,-1,1,0,1,0)),(2,(-1,0,1,0,0,1)),(84,(-1,0,1,0,0,0)),(2,(-1,0,1,0,0,-1)),(8,(0,0,1,-1,0,0))]
def typedRow67 : Residual := [(2,(-1,-1,0,0,1,1)),(112,(-1,-1,0,0,1,0)),(2,(-1,-1,0,0,1,-1)),(174,(-1,0,0,0,0,1)),(1862,(-1,0,0,0,0,0)),(174,(-1,0,0,0,0,-1)),(2,(-1,1,0,0,-1,1)),(88,(-1,1,0,0,-1,0)),(2,(-1,1,0,0,-1,-1)),(102,(0,0,0,-1,0,0)),(50,(0,0,0,-1,0,-1)),(32,(0,1,0,-1,-1,0)),(2,(0,1,0,-1,-1,-1)),(2,(-1,0,-1,0,0,1)),(84,(-1,0,-1,0,0,0)),(2,(-1,0,-1,0,0,-1)),(12,(-1,1,-1,0,-1,0)),(8,(0,0,-1,-1,0,0)),(2,(0,1,-1,-1,-1,0)),(12,(-1,-1,0,0,0,1))]
def typedRow68 : Residual := [(276,(-1,-1,0,0,0,0)),(12,(-1,-1,0,0,0,-1)),(42,(-1,0,0,0,-1,0)),(24,(0,0,0,-1,-1,0)),(2,(0,0,0,-1,-1,-1)),(52,(-1,-1,-1,0,0,0))]
def SixGap22CertRow9 : CertRow := ([(32,(1,1,0,-1,-1,0),(0,-1,0,0,0,0)),(8,(1,0,0,-1,0,-1),(0,0,0,0,-1,0)),(2,(0,0,-1,0,0,1),(0,0,0,0,-1,0)),(92,(0,1,-1,0,-1,0),(0,-1,0,0,0,0)),(2,(0,1,0,0,-1,-1),(0,-1,-1,0,0,0)),(48,(0,-1,0,0,0,0),(0,0,0,-1,0,0)),(10,(1,0,0,-1,0,-1),(-1,-1,0,0,0,0)),(12,(0,-1,-1,0,0,0),(-1,1,0,0,-1,0)),(8,(1,0,-1,-1,0,0),(-1,-1,0,0,0,0)),(10,(1,1,-1,-1,-1,0),(-1,-1,0,0,0,0))],((typedRow65++typedRow66)++(typedRow67++typedRow68)))
def SixPartition22R9PLLLRaw : LPoly := [(26,(-1,-1,-1,0,0,0)),(6,(-1,-1,0,0,0,-1)),(166,(-1,-1,0,0,0,0)),(6,(-1,-1,0,0,0,1)),(1,(-1,-1,0,0,1,-1)),(56,(-1,-1,0,0,1,0)),(1,(-1,-1,0,0,1,1)),(86,(-1,-1,0,1,1,0)),(21,(-1,-1,0,1,1,1)),(6,(-1,-1,1,0,1,0)),(16,(-1,-1,1,1,1,0)),(1,(-1,-1,1,1,1,1)),(-6,(-1,0,-1,0,-1,0)),(1,(-1,0,-1,0,0,-1)),(42,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,0,1)),(29,(-1,0,-1,1,0,0)),(5,(-1,0,-1,1,0,1)),(21,(-1,0,0,0,-1,0))]
def SixPartition22R9PLLLVal : LPoly := [(21,(1,0,0,0,1,0)),(5,(1,0,1,-1,0,-1)),(29,(1,0,1,-1,0,0)),(1,(1,0,1,0,0,-1)),(42,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(-6,(1,0,1,0,1,0)),(1,(1,1,-1,-1,-1,-1)),(16,(1,1,-1,-1,-1,0)),(6,(1,1,-1,0,-1,0)),(21,(1,1,0,-1,-1,-1)),(86,(1,1,0,-1,-1,0)),(1,(1,1,0,0,-1,-1)),(56,(1,1,0,0,-1,0)),(1,(1,1,0,0,-1,1)),(6,(1,1,0,0,0,-1)),(166,(1,1,0,0,0,0)),(6,(1,1,0,0,0,1)),(26,(1,1,1,0,0,0))]

def SixPartition22R9PLLRRaw : LPoly := [(87,(-1,0,0,0,0,-1)),(931,(-1,0,0,0,0,0)),(87,(-1,0,0,0,0,1)),(364,(-1,0,0,1,0,0)),(151,(-1,0,0,1,0,1)),(-16,(-1,0,0,1,1,0)),(-4,(-1,0,0,1,1,1)),(1,(-1,0,1,0,0,-1)),(42,(-1,0,1,0,0,0)),(1,(-1,0,1,0,0,1)),(29,(-1,0,1,1,0,0)),(5,(-1,0,1,1,0,1)),(12,(-1,0,1,1,1,0)),(1,(-1,0,1,1,1,1)),(6,(-1,1,-1,0,-1,0)),(1,(-1,1,0,0,-1,-1)),(56,(-1,1,0,0,-1,0)),(1,(-1,1,0,0,-1,1)),(57,(-1,1,0,1,0,0))]
def SixPartition22R9PLLRVal : LPoly := [(57,(1,-1,0,-1,0,0)),(1,(1,-1,0,0,1,-1)),(56,(1,-1,0,0,1,0)),(1,(1,-1,0,0,1,1)),(6,(1,-1,1,0,1,0)),(1,(1,0,-1,-1,-1,-1)),(12,(1,0,-1,-1,-1,0)),(5,(1,0,-1,-1,0,-1)),(29,(1,0,-1,-1,0,0)),(1,(1,0,-1,0,0,-1)),(42,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(-4,(1,0,0,-1,-1,-1)),(-16,(1,0,0,-1,-1,0)),(151,(1,0,0,-1,0,-1)),(364,(1,0,0,-1,0,0)),(87,(1,0,0,0,0,-1)),(931,(1,0,0,0,0,0)),(87,(1,0,0,0,0,1))]

def SixPartition22R9PLLRaw : LPoly := SixPartition22R9PLLLRaw++SixPartition22R9PLLRRaw
def typedRow69 : LPoly := [(57,(1,-1,0,-1,0,0)),(1,(1,-1,0,0,1,-1)),(56,(1,-1,0,0,1,0)),(1,(1,-1,0,0,1,1)),(6,(1,-1,1,0,1,0)),(1,(1,0,-1,-1,-1,-1)),(12,(1,0,-1,-1,-1,0)),(5,(1,0,-1,-1,0,-1)),(29,(1,0,-1,-1,0,0)),(1,(1,0,-1,0,0,-1)),(42,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(-4,(1,0,0,-1,-1,-1)),(-16,(1,0,0,-1,-1,0)),(151,(1,0,0,-1,0,-1)),(364,(1,0,0,-1,0,0)),(87,(1,0,0,0,0,-1)),(931,(1,0,0,0,0,0)),(87,(1,0,0,0,0,1)),(21,(1,0,0,0,1,0))]
def typedRow70 : LPoly := [(5,(1,0,1,-1,0,-1)),(29,(1,0,1,-1,0,0)),(1,(1,0,1,0,0,-1)),(42,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(-6,(1,0,1,0,1,0)),(1,(1,1,-1,-1,-1,-1)),(16,(1,1,-1,-1,-1,0)),(6,(1,1,-1,0,-1,0)),(21,(1,1,0,-1,-1,-1)),(86,(1,1,0,-1,-1,0)),(1,(1,1,0,0,-1,-1)),(56,(1,1,0,0,-1,0)),(1,(1,1,0,0,-1,1)),(6,(1,1,0,0,0,-1)),(166,(1,1,0,0,0,0)),(6,(1,1,0,0,0,1)),(26,(1,1,1,0,0,0))]
def SixPartition22R9PLLVal : LPoly := (typedRow69++typedRow70)

def SixPartition22R9PLRLRaw : LPoly := [(16,(-1,1,0,1,0,1)),(12,(-1,1,1,1,0,0)),(1,(-1,1,1,1,0,1)),(-4,(0,-1,-1,-1,0,0)),(5,(0,-1,-1,0,0,-1)),(154,(0,-1,-1,0,0,0)),(5,(0,-1,-1,0,0,1)),(-5,(0,-1,0,-1,0,-1)),(-24,(0,-1,0,-1,0,0)),(40,(0,-1,0,0,0,-1)),(572,(0,-1,0,0,0,0)),(40,(0,-1,0,0,0,1)),(72,(0,-1,0,0,1,-1)),(767,(0,-1,0,0,1,0)),(72,(0,-1,0,0,1,1)),(16,(0,-1,0,1,1,0)),(1,(0,-1,0,1,1,1)),(7,(0,-1,1,0,1,-1)),(196,(0,-1,1,0,1,0))]
def SixPartition22R9PLRLVal : LPoly := [(196,(0,1,-1,0,-1,0)),(7,(0,1,-1,0,-1,1)),(1,(0,1,0,-1,-1,-1)),(16,(0,1,0,-1,-1,0)),(72,(0,1,0,0,-1,-1)),(767,(0,1,0,0,-1,0)),(72,(0,1,0,0,-1,1)),(40,(0,1,0,0,0,-1)),(572,(0,1,0,0,0,0)),(40,(0,1,0,0,0,1)),(-24,(0,1,0,1,0,0)),(-5,(0,1,0,1,0,1)),(5,(0,1,1,0,0,-1)),(154,(0,1,1,0,0,0)),(5,(0,1,1,0,0,1)),(-4,(0,1,1,1,0,0)),(1,(1,-1,-1,-1,0,-1)),(12,(1,-1,-1,-1,0,0)),(16,(1,-1,0,-1,0,-1))]

def SixPartition22R9PLRRRaw : LPoly := [(7,(0,-1,1,0,1,1)),(1,(0,-1,1,1,1,0)),(-5,(0,0,-1,-1,-1,0)),(4,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,-1,-1)),(-46,(0,0,-1,0,-1,0)),(-1,(0,0,-1,0,-1,1)),(67,(0,0,-1,0,0,-1)),(872,(0,0,-1,0,0,0)),(67,(0,0,-1,0,0,1)),(4,(0,0,-1,1,0,0)),(1,(0,0,0,-1,-1,-1)),(12,(0,0,0,-1,-1,0)),(25,(0,0,0,-1,0,-1)),(99,(0,0,0,-1,0,0)),(5,(0,0,0,0,-1,-1)),(113,(0,0,0,0,-1,0)),(5,(0,0,0,0,-1,1)),(1363,(0,0,0,0,0,-1))]
def SixPartition22R9PLRRVal : LPoly := [(1363,(0,0,0,0,0,1)),(5,(0,0,0,0,1,-1)),(113,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(99,(0,0,0,1,0,0)),(25,(0,0,0,1,0,1)),(12,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(4,(0,0,1,-1,0,0)),(67,(0,0,1,0,0,-1)),(872,(0,0,1,0,0,0)),(67,(0,0,1,0,0,1)),(-1,(0,0,1,0,1,-1)),(-46,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(4,(0,0,1,1,0,0)),(-5,(0,0,1,1,1,0)),(1,(0,1,-1,-1,-1,0)),(7,(0,1,-1,0,-1,-1))]

def SixPartition22R9PLRRaw : LPoly := SixPartition22R9PLRLRaw++SixPartition22R9PLRRRaw
def typedRow71 : LPoly := [(1363,(0,0,0,0,0,1)),(5,(0,0,0,0,1,-1)),(113,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(99,(0,0,0,1,0,0)),(25,(0,0,0,1,0,1)),(12,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(4,(0,0,1,-1,0,0)),(67,(0,0,1,0,0,-1)),(872,(0,0,1,0,0,0)),(67,(0,0,1,0,0,1)),(-1,(0,0,1,0,1,-1)),(-46,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(4,(0,0,1,1,0,0)),(-5,(0,0,1,1,1,0)),(1,(0,1,-1,-1,-1,0)),(7,(0,1,-1,0,-1,-1)),(196,(0,1,-1,0,-1,0))]
def typedRow72 : LPoly := [(7,(0,1,-1,0,-1,1)),(1,(0,1,0,-1,-1,-1)),(16,(0,1,0,-1,-1,0)),(72,(0,1,0,0,-1,-1)),(767,(0,1,0,0,-1,0)),(72,(0,1,0,0,-1,1)),(40,(0,1,0,0,0,-1)),(572,(0,1,0,0,0,0)),(40,(0,1,0,0,0,1)),(-24,(0,1,0,1,0,0)),(-5,(0,1,0,1,0,1)),(5,(0,1,1,0,0,-1)),(154,(0,1,1,0,0,0)),(5,(0,1,1,0,0,1)),(-4,(0,1,1,1,0,0)),(1,(1,-1,-1,-1,0,-1)),(12,(1,-1,-1,-1,0,0)),(16,(1,-1,0,-1,0,-1))]
def SixPartition22R9PLRVal : LPoly := (typedRow71++typedRow72)

def SixPartition22R9PLRaw : LPoly := SixPartition22R9PLLRaw++SixPartition22R9PLRRaw
def typedRow73 : LPoly := [(1363,(0,0,0,0,0,1)),(5,(0,0,0,0,1,-1)),(113,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(99,(0,0,0,1,0,0)),(25,(0,0,0,1,0,1)),(12,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(4,(0,0,1,-1,0,0)),(67,(0,0,1,0,0,-1)),(872,(0,0,1,0,0,0)),(67,(0,0,1,0,0,1)),(-1,(0,0,1,0,1,-1)),(-46,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(4,(0,0,1,1,0,0)),(-5,(0,0,1,1,1,0)),(1,(0,1,-1,-1,-1,0)),(7,(0,1,-1,0,-1,-1)),(196,(0,1,-1,0,-1,0))]
def typedRow74 : LPoly := [(7,(0,1,-1,0,-1,1)),(1,(0,1,0,-1,-1,-1)),(16,(0,1,0,-1,-1,0)),(72,(0,1,0,0,-1,-1)),(767,(0,1,0,0,-1,0)),(72,(0,1,0,0,-1,1)),(40,(0,1,0,0,0,-1)),(572,(0,1,0,0,0,0)),(40,(0,1,0,0,0,1)),(-24,(0,1,0,1,0,0)),(-5,(0,1,0,1,0,1)),(5,(0,1,1,0,0,-1)),(154,(0,1,1,0,0,0)),(5,(0,1,1,0,0,1)),(-4,(0,1,1,1,0,0)),(1,(1,-1,-1,-1,0,-1)),(12,(1,-1,-1,-1,0,0)),(16,(1,-1,0,-1,0,-1)),(57,(1,-1,0,-1,0,0)),(1,(1,-1,0,0,1,-1))]
def typedRow75 : LPoly := [(56,(1,-1,0,0,1,0)),(1,(1,-1,0,0,1,1)),(6,(1,-1,1,0,1,0)),(1,(1,0,-1,-1,-1,-1)),(12,(1,0,-1,-1,-1,0)),(5,(1,0,-1,-1,0,-1)),(29,(1,0,-1,-1,0,0)),(1,(1,0,-1,0,0,-1)),(42,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(-4,(1,0,0,-1,-1,-1)),(-16,(1,0,0,-1,-1,0)),(151,(1,0,0,-1,0,-1)),(364,(1,0,0,-1,0,0)),(87,(1,0,0,0,0,-1)),(931,(1,0,0,0,0,0)),(87,(1,0,0,0,0,1)),(21,(1,0,0,0,1,0)),(5,(1,0,1,-1,0,-1)),(29,(1,0,1,-1,0,0))]
def typedRow76 : LPoly := [(1,(1,0,1,0,0,-1)),(42,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(-6,(1,0,1,0,1,0)),(1,(1,1,-1,-1,-1,-1)),(16,(1,1,-1,-1,-1,0)),(6,(1,1,-1,0,-1,0)),(21,(1,1,0,-1,-1,-1)),(86,(1,1,0,-1,-1,0)),(1,(1,1,0,0,-1,-1)),(56,(1,1,0,0,-1,0)),(1,(1,1,0,0,-1,1)),(6,(1,1,0,0,0,-1)),(166,(1,1,0,0,0,0)),(6,(1,1,0,0,0,1)),(26,(1,1,1,0,0,0))]
def SixPartition22R9PLVal : LPoly := ((typedRow73++typedRow74)++(typedRow75++typedRow76))

def SixPartition22R9PRLLRaw : LPoly := [(10662,(0,0,0,0,0,0)),(1363,(0,0,0,0,0,1)),(5,(0,0,0,0,1,-1)),(113,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(99,(0,0,0,1,0,0)),(25,(0,0,0,1,0,1)),(12,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(4,(0,0,1,-1,0,0)),(67,(0,0,1,0,0,-1)),(872,(0,0,1,0,0,0)),(67,(0,0,1,0,0,1)),(-1,(0,0,1,0,1,-1)),(-46,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(4,(0,0,1,1,0,0)),(-5,(0,0,1,1,1,0)),(1,(0,1,-1,-1,-1,0))]
def SixPartition22R9PRLLVal : LPoly := [(1363,(0,0,0,0,0,1)),(5,(0,0,0,0,1,-1)),(113,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(99,(0,0,0,1,0,0)),(25,(0,0,0,1,0,1)),(12,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(4,(0,0,1,-1,0,0)),(67,(0,0,1,0,0,-1)),(872,(0,0,1,0,0,0)),(67,(0,0,1,0,0,1)),(-1,(0,0,1,0,1,-1)),(-46,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(4,(0,0,1,1,0,0)),(-5,(0,0,1,1,1,0)),(1,(0,1,-1,-1,-1,0))]

def SixPartition22R9PRLRRaw : LPoly := [(7,(0,1,-1,0,-1,-1)),(196,(0,1,-1,0,-1,0)),(7,(0,1,-1,0,-1,1)),(1,(0,1,0,-1,-1,-1)),(16,(0,1,0,-1,-1,0)),(72,(0,1,0,0,-1,-1)),(767,(0,1,0,0,-1,0)),(72,(0,1,0,0,-1,1)),(40,(0,1,0,0,0,-1)),(572,(0,1,0,0,0,0)),(40,(0,1,0,0,0,1)),(-24,(0,1,0,1,0,0)),(-5,(0,1,0,1,0,1)),(5,(0,1,1,0,0,-1)),(154,(0,1,1,0,0,0)),(5,(0,1,1,0,0,1)),(-4,(0,1,1,1,0,0)),(1,(1,-1,-1,-1,0,-1)),(12,(1,-1,-1,-1,0,0))]
def SixPartition22R9PRLRVal : LPoly := [(7,(0,1,-1,0,-1,-1)),(196,(0,1,-1,0,-1,0)),(7,(0,1,-1,0,-1,1)),(1,(0,1,0,-1,-1,-1)),(16,(0,1,0,-1,-1,0)),(72,(0,1,0,0,-1,-1)),(767,(0,1,0,0,-1,0)),(72,(0,1,0,0,-1,1)),(40,(0,1,0,0,0,-1)),(572,(0,1,0,0,0,0)),(40,(0,1,0,0,0,1)),(-24,(0,1,0,1,0,0)),(-5,(0,1,0,1,0,1)),(5,(0,1,1,0,0,-1)),(154,(0,1,1,0,0,0)),(5,(0,1,1,0,0,1)),(-4,(0,1,1,1,0,0)),(1,(1,-1,-1,-1,0,-1)),(12,(1,-1,-1,-1,0,0))]

def SixPartition22R9PRLRaw : LPoly := SixPartition22R9PRLLRaw++SixPartition22R9PRLRRaw
def typedRow77 : LPoly := [(1363,(0,0,0,0,0,1)),(5,(0,0,0,0,1,-1)),(113,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(99,(0,0,0,1,0,0)),(25,(0,0,0,1,0,1)),(12,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(4,(0,0,1,-1,0,0)),(67,(0,0,1,0,0,-1)),(872,(0,0,1,0,0,0)),(67,(0,0,1,0,0,1)),(-1,(0,0,1,0,1,-1)),(-46,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(4,(0,0,1,1,0,0)),(-5,(0,0,1,1,1,0)),(1,(0,1,-1,-1,-1,0)),(7,(0,1,-1,0,-1,-1)),(196,(0,1,-1,0,-1,0))]
def typedRow78 : LPoly := [(7,(0,1,-1,0,-1,1)),(1,(0,1,0,-1,-1,-1)),(16,(0,1,0,-1,-1,0)),(72,(0,1,0,0,-1,-1)),(767,(0,1,0,0,-1,0)),(72,(0,1,0,0,-1,1)),(40,(0,1,0,0,0,-1)),(572,(0,1,0,0,0,0)),(40,(0,1,0,0,0,1)),(-24,(0,1,0,1,0,0)),(-5,(0,1,0,1,0,1)),(5,(0,1,1,0,0,-1)),(154,(0,1,1,0,0,0)),(5,(0,1,1,0,0,1)),(-4,(0,1,1,1,0,0)),(1,(1,-1,-1,-1,0,-1)),(12,(1,-1,-1,-1,0,0))]
def SixPartition22R9PRLVal : LPoly := (typedRow77++typedRow78)

def SixPartition22R9PRRLRaw : LPoly := [(16,(1,-1,0,-1,0,-1)),(57,(1,-1,0,-1,0,0)),(1,(1,-1,0,0,1,-1)),(56,(1,-1,0,0,1,0)),(1,(1,-1,0,0,1,1)),(6,(1,-1,1,0,1,0)),(1,(1,0,-1,-1,-1,-1)),(12,(1,0,-1,-1,-1,0)),(5,(1,0,-1,-1,0,-1)),(29,(1,0,-1,-1,0,0)),(1,(1,0,-1,0,0,-1)),(42,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(-4,(1,0,0,-1,-1,-1)),(-16,(1,0,0,-1,-1,0)),(151,(1,0,0,-1,0,-1)),(364,(1,0,0,-1,0,0)),(87,(1,0,0,0,0,-1)),(931,(1,0,0,0,0,0))]
def SixPartition22R9PRRLVal : LPoly := [(16,(1,-1,0,-1,0,-1)),(57,(1,-1,0,-1,0,0)),(1,(1,-1,0,0,1,-1)),(56,(1,-1,0,0,1,0)),(1,(1,-1,0,0,1,1)),(6,(1,-1,1,0,1,0)),(1,(1,0,-1,-1,-1,-1)),(12,(1,0,-1,-1,-1,0)),(5,(1,0,-1,-1,0,-1)),(29,(1,0,-1,-1,0,0)),(1,(1,0,-1,0,0,-1)),(42,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(-4,(1,0,0,-1,-1,-1)),(-16,(1,0,0,-1,-1,0)),(151,(1,0,0,-1,0,-1)),(364,(1,0,0,-1,0,0)),(87,(1,0,0,0,0,-1)),(931,(1,0,0,0,0,0))]

def SixPartition22R9PRRRRaw : LPoly := [(87,(1,0,0,0,0,1)),(21,(1,0,0,0,1,0)),(5,(1,0,1,-1,0,-1)),(29,(1,0,1,-1,0,0)),(1,(1,0,1,0,0,-1)),(42,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(-6,(1,0,1,0,1,0)),(1,(1,1,-1,-1,-1,-1)),(16,(1,1,-1,-1,-1,0)),(6,(1,1,-1,0,-1,0)),(21,(1,1,0,-1,-1,-1)),(86,(1,1,0,-1,-1,0)),(1,(1,1,0,0,-1,-1)),(56,(1,1,0,0,-1,0)),(1,(1,1,0,0,-1,1)),(6,(1,1,0,0,0,-1)),(166,(1,1,0,0,0,0)),(6,(1,1,0,0,0,1)),(26,(1,1,1,0,0,0))]
def SixPartition22R9PRRRVal : LPoly := [(87,(1,0,0,0,0,1)),(21,(1,0,0,0,1,0)),(5,(1,0,1,-1,0,-1)),(29,(1,0,1,-1,0,0)),(1,(1,0,1,0,0,-1)),(42,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(-6,(1,0,1,0,1,0)),(1,(1,1,-1,-1,-1,-1)),(16,(1,1,-1,-1,-1,0)),(6,(1,1,-1,0,-1,0)),(21,(1,1,0,-1,-1,-1)),(86,(1,1,0,-1,-1,0)),(1,(1,1,0,0,-1,-1)),(56,(1,1,0,0,-1,0)),(1,(1,1,0,0,-1,1)),(6,(1,1,0,0,0,-1)),(166,(1,1,0,0,0,0)),(6,(1,1,0,0,0,1)),(26,(1,1,1,0,0,0))]

def SixPartition22R9PRRRaw : LPoly := SixPartition22R9PRRLRaw++SixPartition22R9PRRRRaw
def typedRow79 : LPoly := [(16,(1,-1,0,-1,0,-1)),(57,(1,-1,0,-1,0,0)),(1,(1,-1,0,0,1,-1)),(56,(1,-1,0,0,1,0)),(1,(1,-1,0,0,1,1)),(6,(1,-1,1,0,1,0)),(1,(1,0,-1,-1,-1,-1)),(12,(1,0,-1,-1,-1,0)),(5,(1,0,-1,-1,0,-1)),(29,(1,0,-1,-1,0,0)),(1,(1,0,-1,0,0,-1)),(42,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(-4,(1,0,0,-1,-1,-1)),(-16,(1,0,0,-1,-1,0)),(151,(1,0,0,-1,0,-1)),(364,(1,0,0,-1,0,0)),(87,(1,0,0,0,0,-1)),(931,(1,0,0,0,0,0)),(87,(1,0,0,0,0,1))]
def typedRow80 : LPoly := [(21,(1,0,0,0,1,0)),(5,(1,0,1,-1,0,-1)),(29,(1,0,1,-1,0,0)),(1,(1,0,1,0,0,-1)),(42,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(-6,(1,0,1,0,1,0)),(1,(1,1,-1,-1,-1,-1)),(16,(1,1,-1,-1,-1,0)),(6,(1,1,-1,0,-1,0)),(21,(1,1,0,-1,-1,-1)),(86,(1,1,0,-1,-1,0)),(1,(1,1,0,0,-1,-1)),(56,(1,1,0,0,-1,0)),(1,(1,1,0,0,-1,1)),(6,(1,1,0,0,0,-1)),(166,(1,1,0,0,0,0)),(6,(1,1,0,0,0,1)),(26,(1,1,1,0,0,0))]
def SixPartition22R9PRRVal : LPoly := (typedRow79++typedRow80)

def SixPartition22R9PRRaw : LPoly := SixPartition22R9PRLRaw++SixPartition22R9PRRRaw
def typedRow81 : LPoly := [(1363,(0,0,0,0,0,1)),(5,(0,0,0,0,1,-1)),(113,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(99,(0,0,0,1,0,0)),(25,(0,0,0,1,0,1)),(12,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(4,(0,0,1,-1,0,0)),(67,(0,0,1,0,0,-1)),(872,(0,0,1,0,0,0)),(67,(0,0,1,0,0,1)),(-1,(0,0,1,0,1,-1)),(-46,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(4,(0,0,1,1,0,0)),(-5,(0,0,1,1,1,0)),(1,(0,1,-1,-1,-1,0)),(7,(0,1,-1,0,-1,-1)),(196,(0,1,-1,0,-1,0))]
def typedRow82 : LPoly := [(7,(0,1,-1,0,-1,1)),(1,(0,1,0,-1,-1,-1)),(16,(0,1,0,-1,-1,0)),(72,(0,1,0,0,-1,-1)),(767,(0,1,0,0,-1,0)),(72,(0,1,0,0,-1,1)),(40,(0,1,0,0,0,-1)),(572,(0,1,0,0,0,0)),(40,(0,1,0,0,0,1)),(-24,(0,1,0,1,0,0)),(-5,(0,1,0,1,0,1)),(5,(0,1,1,0,0,-1)),(154,(0,1,1,0,0,0)),(5,(0,1,1,0,0,1)),(-4,(0,1,1,1,0,0)),(1,(1,-1,-1,-1,0,-1)),(12,(1,-1,-1,-1,0,0)),(16,(1,-1,0,-1,0,-1)),(57,(1,-1,0,-1,0,0)),(1,(1,-1,0,0,1,-1))]
def typedRow83 : LPoly := [(56,(1,-1,0,0,1,0)),(1,(1,-1,0,0,1,1)),(6,(1,-1,1,0,1,0)),(1,(1,0,-1,-1,-1,-1)),(12,(1,0,-1,-1,-1,0)),(5,(1,0,-1,-1,0,-1)),(29,(1,0,-1,-1,0,0)),(1,(1,0,-1,0,0,-1)),(42,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(-4,(1,0,0,-1,-1,-1)),(-16,(1,0,0,-1,-1,0)),(151,(1,0,0,-1,0,-1)),(364,(1,0,0,-1,0,0)),(87,(1,0,0,0,0,-1)),(931,(1,0,0,0,0,0)),(87,(1,0,0,0,0,1)),(21,(1,0,0,0,1,0)),(5,(1,0,1,-1,0,-1)),(29,(1,0,1,-1,0,0))]
def typedRow84 : LPoly := [(1,(1,0,1,0,0,-1)),(42,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(-6,(1,0,1,0,1,0)),(1,(1,1,-1,-1,-1,-1)),(16,(1,1,-1,-1,-1,0)),(6,(1,1,-1,0,-1,0)),(21,(1,1,0,-1,-1,-1)),(86,(1,1,0,-1,-1,0)),(1,(1,1,0,0,-1,-1)),(56,(1,1,0,0,-1,0)),(1,(1,1,0,0,-1,1)),(6,(1,1,0,0,0,-1)),(166,(1,1,0,0,0,0)),(6,(1,1,0,0,0,1)),(26,(1,1,1,0,0,0))]
def SixPartition22R9PRVal : LPoly := ((typedRow81++typedRow82)++(typedRow83++typedRow84))

def SixPartition22R9PRaw : LPoly := SixPartition22R9PLRaw++SixPartition22R9PRRaw
def typedRow85 : LPoly := [(2726,(0,0,0,0,0,1)),(10,(0,0,0,0,1,-1)),(226,(0,0,0,0,1,0)),(10,(0,0,0,0,1,1)),(198,(0,0,0,1,0,0)),(50,(0,0,0,1,0,1)),(24,(0,0,0,1,1,0)),(2,(0,0,0,1,1,1)),(8,(0,0,1,-1,0,0)),(134,(0,0,1,0,0,-1)),(1744,(0,0,1,0,0,0)),(134,(0,0,1,0,0,1)),(-2,(0,0,1,0,1,-1)),(-92,(0,0,1,0,1,0)),(-2,(0,0,1,0,1,1)),(8,(0,0,1,1,0,0)),(-10,(0,0,1,1,1,0)),(2,(0,1,-1,-1,-1,0)),(14,(0,1,-1,0,-1,-1)),(392,(0,1,-1,0,-1,0))]
def typedRow86 : LPoly := [(14,(0,1,-1,0,-1,1)),(2,(0,1,0,-1,-1,-1)),(32,(0,1,0,-1,-1,0)),(144,(0,1,0,0,-1,-1)),(1534,(0,1,0,0,-1,0)),(144,(0,1,0,0,-1,1)),(80,(0,1,0,0,0,-1)),(1144,(0,1,0,0,0,0)),(80,(0,1,0,0,0,1)),(-48,(0,1,0,1,0,0)),(-10,(0,1,0,1,0,1)),(10,(0,1,1,0,0,-1)),(308,(0,1,1,0,0,0)),(10,(0,1,1,0,0,1)),(-8,(0,1,1,1,0,0)),(2,(1,-1,-1,-1,0,-1)),(24,(1,-1,-1,-1,0,0)),(32,(1,-1,0,-1,0,-1)),(114,(1,-1,0,-1,0,0)),(2,(1,-1,0,0,1,-1))]
def typedRow87 : LPoly := [(112,(1,-1,0,0,1,0)),(2,(1,-1,0,0,1,1)),(12,(1,-1,1,0,1,0)),(2,(1,0,-1,-1,-1,-1)),(24,(1,0,-1,-1,-1,0)),(10,(1,0,-1,-1,0,-1)),(58,(1,0,-1,-1,0,0)),(2,(1,0,-1,0,0,-1)),(84,(1,0,-1,0,0,0)),(2,(1,0,-1,0,0,1)),(-8,(1,0,0,-1,-1,-1)),(-32,(1,0,0,-1,-1,0)),(302,(1,0,0,-1,0,-1)),(728,(1,0,0,-1,0,0)),(174,(1,0,0,0,0,-1)),(1862,(1,0,0,0,0,0)),(174,(1,0,0,0,0,1)),(42,(1,0,0,0,1,0)),(10,(1,0,1,-1,0,-1)),(58,(1,0,1,-1,0,0))]
def typedRow88 : LPoly := [(2,(1,0,1,0,0,-1)),(84,(1,0,1,0,0,0)),(2,(1,0,1,0,0,1)),(-12,(1,0,1,0,1,0)),(2,(1,1,-1,-1,-1,-1)),(32,(1,1,-1,-1,-1,0)),(12,(1,1,-1,0,-1,0)),(42,(1,1,0,-1,-1,-1)),(172,(1,1,0,-1,-1,0)),(2,(1,1,0,0,-1,-1)),(112,(1,1,0,0,-1,0)),(2,(1,1,0,0,-1,1)),(12,(1,1,0,0,0,-1)),(332,(1,1,0,0,0,0)),(12,(1,1,0,0,0,1)),(52,(1,1,1,0,0,0))]
def SixPartition22R9PVal : LPoly := ((typedRow85++typedRow86)++(typedRow87++typedRow88))

def typedRow89 : LPoly := [(64,(1,1,0,-1,-1,0)),(64,(0,-1,0,0,0,0)),(-32,(1,0,0,-1,-1,0)),(16,(1,0,0,-1,0,-1)),(16,(0,0,0,0,-1,0)),(-8,(1,0,0,-1,-1,-1)),(4,(0,0,-1,0,0,1)),(4,(0,0,0,0,-1,0)),(-2,(0,0,-1,0,-1,1)),(184,(0,1,-1,0,-1,0)),(184,(0,-1,0,0,0,0)),(-92,(0,0,-1,0,-1,0)),(4,(0,1,0,0,-1,-1)),(4,(0,-1,-1,0,0,0)),(-2,(0,0,-1,0,-1,-1)),(96,(0,-1,0,0,0,0)),(96,(0,0,0,-1,0,0)),(-48,(0,-1,0,-1,0,0)),(20,(1,0,0,-1,0,-1)),(20,(-1,-1,0,0,0,0))]
def typedRow90 : LPoly := [(-10,(0,-1,0,-1,0,-1)),(24,(0,-1,-1,0,0,0)),(24,(-1,1,0,0,-1,0)),(-12,(-1,0,-1,0,-1,0))]
def SixPartition22R9QLLRaw : LPoly := (typedRow89++typedRow90)
def SixPartition22R9QLLVal : LPoly := [(20,(0,0,0,0,1,0)),(96,(0,0,0,1,0,0)),(4,(0,0,1,0,0,-1)),(-2,(0,0,1,0,1,-1)),(-92,(0,0,1,0,1,0)),(-2,(0,0,1,0,1,1)),(184,(0,1,-1,0,-1,0)),(4,(0,1,0,0,-1,-1)),(344,(0,1,0,0,0,0)),(-48,(0,1,0,1,0,0)),(-10,(0,1,0,1,0,1)),(28,(0,1,1,0,0,0)),(24,(1,-1,0,0,1,0)),(-8,(1,0,0,-1,-1,-1)),(-32,(1,0,0,-1,-1,0)),(36,(1,0,0,-1,0,-1)),(-12,(1,0,1,0,1,0)),(64,(1,1,0,-1,-1,0)),(20,(1,1,0,0,0,0))]

def typedRow91 : LPoly := [(16,(1,0,-1,-1,0,0)),(16,(-1,-1,0,0,0,0)),(-8,(0,-1,-1,-1,0,0)),(20,(1,1,-1,-1,-1,0)),(20,(-1,-1,0,0,0,0)),(-10,(0,0,-1,-1,-1,0)),(2726,(0,0,0,0,0,-1)),(144,(0,1,0,0,-1,1)),(1534,(0,1,0,0,-1,0)),(140,(0,1,0,0,-1,-1)),(728,(1,0,0,-1,0,0)),(266,(1,0,0,-1,0,-1)),(108,(1,1,0,-1,-1,0)),(42,(1,1,0,-1,-1,-1)),(10,(-1,0,-1,1,0,1)),(58,(-1,0,-1,1,0,0)),(130,(0,0,-1,0,0,1)),(1744,(0,0,-1,0,0,0)),(134,(0,0,-1,0,0,-1)),(14,(0,1,-1,0,-1,1))]
def typedRow92 : LPoly := [(208,(0,1,-1,0,-1,0)),(14,(0,1,-1,0,-1,-1)),(42,(1,0,-1,-1,0,0)),(10,(1,0,-1,-1,0,-1))]
def SixPartition22R9QLRRaw : LPoly := (typedRow91++typedRow92)
def typedRow93 : LPoly := [(2726,(0,0,0,0,0,1)),(130,(0,0,1,0,0,-1)),(1744,(0,0,1,0,0,0)),(134,(0,0,1,0,0,1)),(-10,(0,0,1,1,1,0)),(14,(0,1,-1,0,-1,-1)),(208,(0,1,-1,0,-1,0)),(14,(0,1,-1,0,-1,1)),(140,(0,1,0,0,-1,-1)),(1534,(0,1,0,0,-1,0)),(144,(0,1,0,0,-1,1)),(-8,(0,1,1,1,0,0)),(10,(1,0,-1,-1,0,-1)),(58,(1,0,-1,-1,0,0)),(266,(1,0,0,-1,0,-1)),(728,(1,0,0,-1,0,0)),(10,(1,0,1,-1,0,-1)),(58,(1,0,1,-1,0,0)),(20,(1,1,-1,-1,-1,0)),(42,(1,1,0,-1,-1,-1))]
def typedRow94 : LPoly := [(108,(1,1,0,-1,-1,0)),(36,(1,1,0,0,0,0))]
def SixPartition22R9QLRVal : LPoly := (typedRow93++typedRow94)

def SixPartition22R9QLRaw : LPoly := SixPartition22R9QLLRaw++SixPartition22R9QLRRaw
def typedRow95 : LPoly := [(2726,(0,0,0,0,0,1)),(20,(0,0,0,0,1,0)),(96,(0,0,0,1,0,0)),(134,(0,0,1,0,0,-1)),(1744,(0,0,1,0,0,0)),(134,(0,0,1,0,0,1)),(-2,(0,0,1,0,1,-1)),(-92,(0,0,1,0,1,0)),(-2,(0,0,1,0,1,1)),(-10,(0,0,1,1,1,0)),(14,(0,1,-1,0,-1,-1)),(392,(0,1,-1,0,-1,0)),(14,(0,1,-1,0,-1,1)),(144,(0,1,0,0,-1,-1)),(1534,(0,1,0,0,-1,0)),(144,(0,1,0,0,-1,1)),(344,(0,1,0,0,0,0)),(-48,(0,1,0,1,0,0)),(-10,(0,1,0,1,0,1)),(28,(0,1,1,0,0,0))]
def typedRow96 : LPoly := [(-8,(0,1,1,1,0,0)),(24,(1,-1,0,0,1,0)),(10,(1,0,-1,-1,0,-1)),(58,(1,0,-1,-1,0,0)),(-8,(1,0,0,-1,-1,-1)),(-32,(1,0,0,-1,-1,0)),(302,(1,0,0,-1,0,-1)),(728,(1,0,0,-1,0,0)),(10,(1,0,1,-1,0,-1)),(58,(1,0,1,-1,0,0)),(-12,(1,0,1,0,1,0)),(20,(1,1,-1,-1,-1,0)),(42,(1,1,0,-1,-1,-1)),(172,(1,1,0,-1,-1,0)),(56,(1,1,0,0,0,0))]
def SixPartition22R9QLVal : LPoly := (typedRow95++typedRow96)

def typedRow97 : LPoly := [(12,(1,1,-1,-1,-1,0)),(2,(1,1,-1,-1,-1,-1)),(80,(0,-1,0,0,0,1)),(800,(0,-1,0,0,0,0)),(80,(0,-1,0,0,0,-1)),(10,(0,0,0,0,-1,1)),(206,(0,0,0,0,-1,0)),(10,(0,0,0,0,-1,-1)),(114,(1,-1,0,-1,0,0)),(32,(1,-1,0,-1,0,-1)),(10,(0,-1,-1,0,0,1)),(280,(0,-1,-1,0,0,0)),(10,(0,-1,-1,0,0,-1)),(24,(1,-1,-1,-1,0,0)),(2,(1,-1,-1,-1,0,-1)),(24,(1,0,-1,-1,-1,0)),(2,(1,0,-1,-1,-1,-1)),(12,(-1,-1,1,0,1,0)),(2,(-1,0,1,0,0,1)),(84,(-1,0,1,0,0,0))]
def typedRow98 : LPoly := [(2,(-1,0,1,0,0,-1)),(8,(0,0,1,-1,0,0)),(2,(-1,-1,0,0,1,1)),(112,(-1,-1,0,0,1,0))]
def SixPartition22R9QRLRaw : LPoly := (typedRow97++typedRow98)
def typedRow99 : LPoly := [(10,(0,0,0,0,1,-1)),(206,(0,0,0,0,1,0)),(10,(0,0,0,0,1,1)),(8,(0,0,1,-1,0,0)),(80,(0,1,0,0,0,-1)),(800,(0,1,0,0,0,0)),(80,(0,1,0,0,0,1)),(10,(0,1,1,0,0,-1)),(280,(0,1,1,0,0,0)),(10,(0,1,1,0,0,1)),(2,(1,-1,-1,-1,0,-1)),(24,(1,-1,-1,-1,0,0)),(32,(1,-1,0,-1,0,-1)),(114,(1,-1,0,-1,0,0)),(2,(1,0,-1,-1,-1,-1)),(24,(1,0,-1,-1,-1,0)),(2,(1,0,-1,0,0,-1)),(84,(1,0,-1,0,0,0)),(2,(1,0,-1,0,0,1)),(2,(1,1,-1,-1,-1,-1))]
def typedRow100 : LPoly := [(12,(1,1,-1,-1,-1,0)),(12,(1,1,-1,0,-1,0)),(2,(1,1,0,0,-1,-1)),(112,(1,1,0,0,-1,0))]
def SixPartition22R9QRLVal : LPoly := (typedRow99++typedRow100)

def typedRow101 : LPoly := [(2,(-1,-1,0,0,1,-1)),(174,(-1,0,0,0,0,1)),(1862,(-1,0,0,0,0,0)),(174,(-1,0,0,0,0,-1)),(2,(-1,1,0,0,-1,1)),(88,(-1,1,0,0,-1,0)),(2,(-1,1,0,0,-1,-1)),(102,(0,0,0,-1,0,0)),(50,(0,0,0,-1,0,-1)),(32,(0,1,0,-1,-1,0)),(2,(0,1,0,-1,-1,-1)),(2,(-1,0,-1,0,0,1)),(84,(-1,0,-1,0,0,0)),(2,(-1,0,-1,0,0,-1)),(12,(-1,1,-1,0,-1,0)),(8,(0,0,-1,-1,0,0)),(2,(0,1,-1,-1,-1,0)),(12,(-1,-1,0,0,0,1)),(276,(-1,-1,0,0,0,0)),(12,(-1,-1,0,0,0,-1))]
def typedRow102 : LPoly := [(42,(-1,0,0,0,-1,0)),(24,(0,0,0,-1,-1,0)),(2,(0,0,0,-1,-1,-1)),(52,(-1,-1,-1,0,0,0))]
def SixPartition22R9QRRRaw : LPoly := (typedRow101++typedRow102)
def typedRow103 : LPoly := [(102,(0,0,0,1,0,0)),(50,(0,0,0,1,0,1)),(24,(0,0,0,1,1,0)),(2,(0,0,0,1,1,1)),(8,(0,0,1,1,0,0)),(2,(0,1,-1,-1,-1,0)),(2,(0,1,0,-1,-1,-1)),(32,(0,1,0,-1,-1,0)),(2,(1,-1,0,0,1,-1)),(88,(1,-1,0,0,1,0)),(2,(1,-1,0,0,1,1)),(12,(1,-1,1,0,1,0)),(174,(1,0,0,0,0,-1)),(1862,(1,0,0,0,0,0)),(174,(1,0,0,0,0,1)),(42,(1,0,0,0,1,0)),(2,(1,0,1,0,0,-1)),(84,(1,0,1,0,0,0)),(2,(1,0,1,0,0,1)),(2,(1,1,0,0,-1,1))]
def typedRow104 : LPoly := [(12,(1,1,0,0,0,-1)),(276,(1,1,0,0,0,0)),(12,(1,1,0,0,0,1)),(52,(1,1,1,0,0,0))]
def SixPartition22R9QRRVal : LPoly := (typedRow103++typedRow104)

def SixPartition22R9QRRaw : LPoly := SixPartition22R9QRLRaw++SixPartition22R9QRRRaw
def typedRow105 : LPoly := [(10,(0,0,0,0,1,-1)),(206,(0,0,0,0,1,0)),(10,(0,0,0,0,1,1)),(102,(0,0,0,1,0,0)),(50,(0,0,0,1,0,1)),(24,(0,0,0,1,1,0)),(2,(0,0,0,1,1,1)),(8,(0,0,1,-1,0,0)),(8,(0,0,1,1,0,0)),(2,(0,1,-1,-1,-1,0)),(2,(0,1,0,-1,-1,-1)),(32,(0,1,0,-1,-1,0)),(80,(0,1,0,0,0,-1)),(800,(0,1,0,0,0,0)),(80,(0,1,0,0,0,1)),(10,(0,1,1,0,0,-1)),(280,(0,1,1,0,0,0)),(10,(0,1,1,0,0,1)),(2,(1,-1,-1,-1,0,-1)),(24,(1,-1,-1,-1,0,0))]
def typedRow106 : LPoly := [(32,(1,-1,0,-1,0,-1)),(114,(1,-1,0,-1,0,0)),(2,(1,-1,0,0,1,-1)),(88,(1,-1,0,0,1,0)),(2,(1,-1,0,0,1,1)),(12,(1,-1,1,0,1,0)),(2,(1,0,-1,-1,-1,-1)),(24,(1,0,-1,-1,-1,0)),(2,(1,0,-1,0,0,-1)),(84,(1,0,-1,0,0,0)),(2,(1,0,-1,0,0,1)),(174,(1,0,0,0,0,-1)),(1862,(1,0,0,0,0,0)),(174,(1,0,0,0,0,1)),(42,(1,0,0,0,1,0)),(2,(1,0,1,0,0,-1)),(84,(1,0,1,0,0,0)),(2,(1,0,1,0,0,1)),(2,(1,1,-1,-1,-1,-1)),(12,(1,1,-1,-1,-1,0))]
def typedRow107 : LPoly := [(12,(1,1,-1,0,-1,0)),(2,(1,1,0,0,-1,-1)),(112,(1,1,0,0,-1,0)),(2,(1,1,0,0,-1,1)),(12,(1,1,0,0,0,-1)),(276,(1,1,0,0,0,0)),(12,(1,1,0,0,0,1)),(52,(1,1,1,0,0,0))]
def SixPartition22R9QRVal : LPoly := (typedRow105++(typedRow106++typedRow107))

def SixPartition22R9QRaw : LPoly := SixPartition22R9QLRaw++SixPartition22R9QRRaw
def typedRow108 : LPoly := [(2726,(0,0,0,0,0,1)),(10,(0,0,0,0,1,-1)),(226,(0,0,0,0,1,0)),(10,(0,0,0,0,1,1)),(198,(0,0,0,1,0,0)),(50,(0,0,0,1,0,1)),(24,(0,0,0,1,1,0)),(2,(0,0,0,1,1,1)),(8,(0,0,1,-1,0,0)),(134,(0,0,1,0,0,-1)),(1744,(0,0,1,0,0,0)),(134,(0,0,1,0,0,1)),(-2,(0,0,1,0,1,-1)),(-92,(0,0,1,0,1,0)),(-2,(0,0,1,0,1,1)),(8,(0,0,1,1,0,0)),(-10,(0,0,1,1,1,0)),(2,(0,1,-1,-1,-1,0)),(14,(0,1,-1,0,-1,-1)),(392,(0,1,-1,0,-1,0))]
def typedRow109 : LPoly := [(14,(0,1,-1,0,-1,1)),(2,(0,1,0,-1,-1,-1)),(32,(0,1,0,-1,-1,0)),(144,(0,1,0,0,-1,-1)),(1534,(0,1,0,0,-1,0)),(144,(0,1,0,0,-1,1)),(80,(0,1,0,0,0,-1)),(1144,(0,1,0,0,0,0)),(80,(0,1,0,0,0,1)),(-48,(0,1,0,1,0,0)),(-10,(0,1,0,1,0,1)),(10,(0,1,1,0,0,-1)),(308,(0,1,1,0,0,0)),(10,(0,1,1,0,0,1)),(-8,(0,1,1,1,0,0)),(2,(1,-1,-1,-1,0,-1)),(24,(1,-1,-1,-1,0,0)),(32,(1,-1,0,-1,0,-1)),(114,(1,-1,0,-1,0,0)),(2,(1,-1,0,0,1,-1))]
def typedRow110 : LPoly := [(112,(1,-1,0,0,1,0)),(2,(1,-1,0,0,1,1)),(12,(1,-1,1,0,1,0)),(2,(1,0,-1,-1,-1,-1)),(24,(1,0,-1,-1,-1,0)),(10,(1,0,-1,-1,0,-1)),(58,(1,0,-1,-1,0,0)),(2,(1,0,-1,0,0,-1)),(84,(1,0,-1,0,0,0)),(2,(1,0,-1,0,0,1)),(-8,(1,0,0,-1,-1,-1)),(-32,(1,0,0,-1,-1,0)),(302,(1,0,0,-1,0,-1)),(728,(1,0,0,-1,0,0)),(174,(1,0,0,0,0,-1)),(1862,(1,0,0,0,0,0)),(174,(1,0,0,0,0,1)),(42,(1,0,0,0,1,0)),(10,(1,0,1,-1,0,-1)),(58,(1,0,1,-1,0,0))]
def typedRow111 : LPoly := [(2,(1,0,1,0,0,-1)),(84,(1,0,1,0,0,0)),(2,(1,0,1,0,0,1)),(-12,(1,0,1,0,1,0)),(2,(1,1,-1,-1,-1,-1)),(32,(1,1,-1,-1,-1,0)),(12,(1,1,-1,0,-1,0)),(42,(1,1,0,-1,-1,-1)),(172,(1,1,0,-1,-1,0)),(2,(1,1,0,0,-1,-1)),(112,(1,1,0,0,-1,0)),(2,(1,1,0,0,-1,1)),(12,(1,1,0,0,0,-1)),(332,(1,1,0,0,0,0)),(12,(1,1,0,0,0,1)),(52,(1,1,1,0,0,0))]
def SixPartition22R9QVal : LPoly := ((typedRow108++typedRow109)++(typedRow110++typedRow111))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R9PLLLEq : normGapFuel 150 SixPartition22R9PLLLRaw = SixPartition22R9PLLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R9PLLREq : normGapFuel 150 SixPartition22R9PLLRRaw = SixPartition22R9PLLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R9PLLEq : normGapFuel 151 SixPartition22R9PLLRaw = SixPartition22R9PLLVal := by
  change addLP (normGapFuel 150 SixPartition22R9PLLLRaw) (normGapFuel 150 SixPartition22R9PLLRRaw) = SixPartition22R9PLLVal
  rw [SixPartition22R9PLLLEq,SixPartition22R9PLLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R9PLRLEq : normGapFuel 150 SixPartition22R9PLRLRaw = SixPartition22R9PLRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R9PLRREq : normGapFuel 150 SixPartition22R9PLRRRaw = SixPartition22R9PLRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R9PLREq : normGapFuel 151 SixPartition22R9PLRRaw = SixPartition22R9PLRVal := by
  change addLP (normGapFuel 150 SixPartition22R9PLRLRaw) (normGapFuel 150 SixPartition22R9PLRRRaw) = SixPartition22R9PLRVal
  rw [SixPartition22R9PLRLEq,SixPartition22R9PLRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R9PLEq : normGapFuel 152 SixPartition22R9PLRaw = SixPartition22R9PLVal := by
  change addLP (normGapFuel 151 SixPartition22R9PLLRaw) (normGapFuel 151 SixPartition22R9PLRRaw) = SixPartition22R9PLVal
  rw [SixPartition22R9PLLEq,SixPartition22R9PLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R9PRLLEq : normGapFuel 150 SixPartition22R9PRLLRaw = SixPartition22R9PRLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R9PRLREq : normGapFuel 150 SixPartition22R9PRLRRaw = SixPartition22R9PRLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R9PRLEq : normGapFuel 151 SixPartition22R9PRLRaw = SixPartition22R9PRLVal := by
  change addLP (normGapFuel 150 SixPartition22R9PRLLRaw) (normGapFuel 150 SixPartition22R9PRLRRaw) = SixPartition22R9PRLVal
  rw [SixPartition22R9PRLLEq,SixPartition22R9PRLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R9PRRLEq : normGapFuel 150 SixPartition22R9PRRLRaw = SixPartition22R9PRRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R9PRRREq : normGapFuel 150 SixPartition22R9PRRRRaw = SixPartition22R9PRRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R9PRREq : normGapFuel 151 SixPartition22R9PRRRaw = SixPartition22R9PRRVal := by
  change addLP (normGapFuel 150 SixPartition22R9PRRLRaw) (normGapFuel 150 SixPartition22R9PRRRRaw) = SixPartition22R9PRRVal
  rw [SixPartition22R9PRRLEq,SixPartition22R9PRRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R9PREq : normGapFuel 152 SixPartition22R9PRRaw = SixPartition22R9PRVal := by
  change addLP (normGapFuel 151 SixPartition22R9PRLRaw) (normGapFuel 151 SixPartition22R9PRRRaw) = SixPartition22R9PRVal
  rw [SixPartition22R9PRLEq,SixPartition22R9PRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R9PEq : normGapFuel 153 SixPartition22R9PRaw = SixPartition22R9PVal := by
  change addLP (normGapFuel 152 SixPartition22R9PLRaw) (normGapFuel 152 SixPartition22R9PRRaw) = SixPartition22R9PVal
  rw [SixPartition22R9PLEq,SixPartition22R9PREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R9QLLEq : normGapFuel 94 SixPartition22R9QLLRaw = SixPartition22R9QLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R9QLREq : normGapFuel 94 SixPartition22R9QLRRaw = SixPartition22R9QLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R9QLEq : normGapFuel 95 SixPartition22R9QLRaw = SixPartition22R9QLVal := by
  change addLP (normGapFuel 94 SixPartition22R9QLLRaw) (normGapFuel 94 SixPartition22R9QLRRaw) = SixPartition22R9QLVal
  rw [SixPartition22R9QLLEq,SixPartition22R9QLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R9QRLEq : normGapFuel 94 SixPartition22R9QRLRaw = SixPartition22R9QRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R9QRREq : normGapFuel 94 SixPartition22R9QRRRaw = SixPartition22R9QRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R9QREq : normGapFuel 95 SixPartition22R9QRRaw = SixPartition22R9QRVal := by
  change addLP (normGapFuel 94 SixPartition22R9QRLRaw) (normGapFuel 94 SixPartition22R9QRRRaw) = SixPartition22R9QRVal
  rw [SixPartition22R9QRLEq,SixPartition22R9QRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R9QEq : normGapFuel 96 SixPartition22R9QRaw = SixPartition22R9QVal := by
  change addLP (normGapFuel 95 SixPartition22R9QLRaw) (normGapFuel 95 SixPartition22R9QRRaw) = SixPartition22R9QVal
  rw [SixPartition22R9QLEq,SixPartition22R9QREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap22CompRow9 : normGapLP SixGap22Row9=normGapLP (compLP SixGap22CertRow9.1 SixGap22CertRow9.2) := by
  change normGapFuel 153 SixPartition22R9PRaw=normGapFuel 96 SixPartition22R9QRaw
  rw [SixPartition22R9PEq,SixPartition22R9QEq]
  rfl

def typedRow112 : LPoly := [(1,(-1,-1,-1,0,0,-1)),(27,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,0,0,1)),(10,(-1,-1,0,0,0,-1)),(78,(-1,-1,0,0,0,0)),(10,(-1,-1,0,0,0,1)),(4,(-1,-1,0,0,1,-1)),(35,(-1,-1,0,0,1,0)),(4,(-1,-1,0,0,1,1)),(35,(-1,-1,0,1,1,0)),(20,(-1,-1,0,1,1,1)),(9,(-1,-1,1,0,1,0)),(13,(-1,-1,1,1,1,0)),(4,(-1,-1,1,1,1,1)),(-9,(-1,0,-1,0,-1,0)),(3,(-1,0,-1,0,0,-1)),(18,(-1,0,-1,0,0,0)),(3,(-1,0,-1,0,0,1)),(16,(-1,0,-1,1,0,0)),(7,(-1,0,-1,1,0,1))]
def typedRow113 : LPoly := [(1,(-1,0,0,0,-1,-1)),(20,(-1,0,0,0,-1,0)),(1,(-1,0,0,0,-1,1)),(58,(-1,0,0,0,0,-1)),(255,(-1,0,0,0,0,0)),(58,(-1,0,0,0,0,1)),(95,(-1,0,0,1,0,0)),(68,(-1,0,0,1,0,1)),(-4,(-1,0,0,1,1,0)),(-4,(-1,0,0,1,1,1)),(3,(-1,0,1,0,0,-1)),(18,(-1,0,1,0,0,0)),(3,(-1,0,1,0,0,1)),(16,(-1,0,1,1,0,0)),(7,(-1,0,1,1,0,1)),(9,(-1,0,1,1,1,0)),(3,(-1,0,1,1,1,1)),(9,(-1,1,-1,0,-1,0)),(4,(-1,1,0,0,-1,-1)),(35,(-1,1,0,0,-1,0))]
def typedRow114 : LPoly := [(4,(-1,1,0,0,-1,1)),(19,(-1,1,0,1,0,0)),(13,(-1,1,0,1,0,1)),(9,(-1,1,1,1,0,0)),(3,(-1,1,1,1,0,1)),(-1,(0,-1,-1,-1,0,-1)),(-4,(0,-1,-1,-1,0,0)),(7,(0,-1,-1,0,0,-1)),(69,(0,-1,-1,0,0,0)),(7,(0,-1,-1,0,0,1)),(-6,(0,-1,0,-1,0,-1)),(-9,(0,-1,0,-1,0,0)),(22,(0,-1,0,0,0,-1)),(154,(0,-1,0,0,0,0)),(22,(0,-1,0,0,0,1)),(48,(0,-1,0,0,1,-1)),(210,(0,-1,0,0,1,0)),(48,(0,-1,0,0,1,1)),(13,(0,-1,0,1,1,0)),(4,(0,-1,0,1,1,1))]
def typedRow115 : LPoly := [(13,(0,-1,1,0,1,-1)),(86,(0,-1,1,0,1,0)),(13,(0,-1,1,0,1,1)),(3,(0,-1,1,1,1,0)),(-1,(0,0,-1,-1,-1,-1)),(-7,(0,0,-1,-1,-1,0)),(1,(0,0,-1,-1,0,-1)),(4,(0,0,-1,-1,0,0)),(-3,(0,0,-1,0,-1,-1)),(-21,(0,0,-1,0,-1,0)),(-3,(0,0,-1,0,-1,1)),(41,(0,0,-1,0,0,-1)),(239,(0,0,-1,0,0,0)),(41,(0,0,-1,0,0,1)),(4,(0,0,-1,1,0,0)),(1,(0,0,-1,1,0,1)),(3,(0,0,0,-1,-1,-1)),(9,(0,0,0,-1,-1,0)),(23,(0,0,0,-1,0,-1)),(38,(0,0,0,-1,0,0))]
def typedRow116 : LPoly := [(7,(0,0,0,0,-1,-1)),(44,(0,0,0,0,-1,0)),(7,(0,0,0,0,-1,1)),(404,(0,0,0,0,0,-1)),(1784,(0,0,0,0,0,0)),(404,(0,0,0,0,0,1)),(7,(0,0,0,0,1,-1)),(44,(0,0,0,0,1,0)),(7,(0,0,0,0,1,1)),(38,(0,0,0,1,0,0)),(23,(0,0,0,1,0,1)),(9,(0,0,0,1,1,0)),(3,(0,0,0,1,1,1)),(1,(0,0,1,-1,0,-1)),(4,(0,0,1,-1,0,0)),(41,(0,0,1,0,0,-1)),(239,(0,0,1,0,0,0)),(41,(0,0,1,0,0,1)),(-3,(0,0,1,0,1,-1)),(-21,(0,0,1,0,1,0))]
def typedRow117 : LPoly := [(-3,(0,0,1,0,1,1)),(4,(0,0,1,1,0,0)),(1,(0,0,1,1,0,1)),(-7,(0,0,1,1,1,0)),(-1,(0,0,1,1,1,1)),(3,(0,1,-1,-1,-1,0)),(13,(0,1,-1,0,-1,-1)),(86,(0,1,-1,0,-1,0)),(13,(0,1,-1,0,-1,1)),(4,(0,1,0,-1,-1,-1)),(13,(0,1,0,-1,-1,0)),(48,(0,1,0,0,-1,-1)),(210,(0,1,0,0,-1,0)),(48,(0,1,0,0,-1,1)),(22,(0,1,0,0,0,-1)),(154,(0,1,0,0,0,0)),(22,(0,1,0,0,0,1)),(-9,(0,1,0,1,0,0)),(-6,(0,1,0,1,0,1)),(7,(0,1,1,0,0,-1))]
def typedRow118 : LPoly := [(69,(0,1,1,0,0,0)),(7,(0,1,1,0,0,1)),(-4,(0,1,1,1,0,0)),(-1,(0,1,1,1,0,1)),(3,(1,-1,-1,-1,0,-1)),(9,(1,-1,-1,-1,0,0)),(13,(1,-1,0,-1,0,-1)),(19,(1,-1,0,-1,0,0)),(4,(1,-1,0,0,1,-1)),(35,(1,-1,0,0,1,0)),(4,(1,-1,0,0,1,1)),(9,(1,-1,1,0,1,0)),(3,(1,0,-1,-1,-1,-1)),(9,(1,0,-1,-1,-1,0)),(7,(1,0,-1,-1,0,-1)),(16,(1,0,-1,-1,0,0)),(3,(1,0,-1,0,0,-1)),(18,(1,0,-1,0,0,0)),(3,(1,0,-1,0,0,1)),(-4,(1,0,0,-1,-1,-1))]
def typedRow119 : LPoly := [(-4,(1,0,0,-1,-1,0)),(68,(1,0,0,-1,0,-1)),(95,(1,0,0,-1,0,0)),(58,(1,0,0,0,0,-1)),(255,(1,0,0,0,0,0)),(58,(1,0,0,0,0,1)),(1,(1,0,0,0,1,-1)),(20,(1,0,0,0,1,0)),(1,(1,0,0,0,1,1)),(7,(1,0,1,-1,0,-1)),(16,(1,0,1,-1,0,0)),(3,(1,0,1,0,0,-1)),(18,(1,0,1,0,0,0)),(3,(1,0,1,0,0,1)),(-9,(1,0,1,0,1,0)),(4,(1,1,-1,-1,-1,-1)),(13,(1,1,-1,-1,-1,0)),(9,(1,1,-1,0,-1,0)),(20,(1,1,0,-1,-1,-1)),(35,(1,1,0,-1,-1,0))]
def typedRow120 : LPoly := [(4,(1,1,0,0,-1,-1)),(35,(1,1,0,0,-1,0)),(4,(1,1,0,0,-1,1)),(10,(1,1,0,0,0,-1)),(78,(1,1,0,0,0,0)),(10,(1,1,0,0,0,1)),(1,(1,1,1,0,0,-1)),(27,(1,1,1,0,0,0)),(1,(1,1,1,0,0,1))]
def SixGap22Row10 : LPoly := (((typedRow112++typedRow113)++(typedRow114++typedRow115))++((typedRow116++typedRow117)++(typedRow118++(typedRow119++typedRow120))))
def typedRow121 : Residual := [(808,(0,0,0,0,0,-1)),(84,(0,1,0,0,-1,1)),(420,(0,1,0,0,-1,0)),(84,(0,1,0,0,-1,-1)),(190,(1,0,0,-1,0,0)),(136,(1,0,0,-1,0,-1)),(54,(1,1,0,-1,-1,0)),(24,(1,1,0,-1,-1,-1)),(14,(-1,0,-1,1,0,1)),(32,(-1,0,-1,1,0,0)),(82,(0,0,-1,0,0,1)),(478,(0,0,-1,0,0,0)),(82,(0,0,-1,0,0,-1)),(26,(0,1,-1,0,-1,1)),(52,(0,1,-1,0,-1,0)),(26,(0,1,-1,0,-1,-1)),(16,(1,0,-1,-1,0,0)),(10,(1,0,-1,-1,0,-1)),(18,(1,1,-1,-1,-1,0)),(8,(1,1,-1,-1,-1,-1))]
def typedRow122 : Residual := [(44,(0,-1,0,0,0,1)),(132,(0,-1,0,0,0,0)),(44,(0,-1,0,0,0,-1)),(14,(0,0,0,0,-1,1)),(88,(0,0,0,0,-1,0)),(14,(0,0,0,0,-1,-1)),(38,(1,-1,0,-1,0,0)),(26,(1,-1,0,-1,0,-1)),(14,(0,-1,-1,0,0,1)),(90,(0,-1,-1,0,0,0)),(14,(0,-1,-1,0,0,-1)),(18,(1,-1,-1,-1,0,0)),(6,(1,-1,-1,-1,0,-1)),(18,(1,0,-1,-1,-1,0)),(6,(1,0,-1,-1,-1,-1)),(18,(-1,-1,1,0,1,0)),(6,(-1,0,1,0,0,1)),(36,(-1,0,1,0,0,0)),(6,(-1,0,1,0,0,-1)),(8,(0,0,1,-1,0,0))]
def typedRow123 : Residual := [(2,(0,0,1,-1,0,-1)),(8,(-1,-1,0,0,1,1)),(70,(-1,-1,0,0,1,0)),(8,(-1,-1,0,0,1,-1)),(116,(-1,0,0,0,0,1)),(510,(-1,0,0,0,0,0)),(116,(-1,0,0,0,0,-1)),(8,(-1,1,0,0,-1,1)),(70,(-1,1,0,0,-1,0)),(8,(-1,1,0,0,-1,-1)),(40,(0,0,0,-1,0,0)),(22,(0,0,0,-1,0,-1)),(2,(0,1,0,-1,-1,0)),(8,(0,1,0,-1,-1,-1)),(6,(-1,0,-1,0,0,1)),(36,(-1,0,-1,0,0,0)),(6,(-1,0,-1,0,0,-1)),(18,(-1,1,-1,0,-1,0)),(8,(0,0,-1,-1,0,0)),(2,(0,0,-1,-1,0,-1))]
def typedRow124 : Residual := [(6,(0,1,-1,-1,-1,0)),(20,(-1,-1,0,0,0,1)),(96,(-1,-1,0,0,0,0)),(16,(-1,-1,0,0,0,-1)),(2,(-1,0,0,0,-1,1)),(40,(-1,0,0,0,-1,0)),(2,(-1,0,0,0,-1,-1)),(18,(0,0,0,-1,-1,0)),(6,(0,0,0,-1,-1,-1)),(2,(-1,-1,-1,0,0,1)),(54,(-1,-1,-1,0,0,0)),(2,(-1,-1,-1,0,0,-1))]
def SixGap22CertRow10 : CertRow := ([(8,(1,1,0,-1,-1,0),(0,-1,0,0,0,0)),(8,(1,1,0,-1,-1,-1),(0,-1,0,0,0,0)),(6,(0,1,0,0,-1,1),(0,-1,-1,0,0,0)),(42,(0,1,-1,0,-1,0),(0,-1,0,0,0,0)),(6,(0,1,0,0,-1,-1),(0,-1,-1,0,0,0)),(18,(0,-1,0,0,0,0),(0,0,0,-1,0,0)),(12,(0,-1,0,0,0,0),(0,0,0,-1,0,-1)),(18,(0,1,-1,0,-1,0),(-1,-1,0,0,0,0)),(8,(1,0,-1,-1,0,0),(-1,-1,0,0,0,0)),(2,(1,0,-1,-1,0,-1),(-1,-1,0,0,0,0)),(2,(1,1,-1,-1,-1,0),(-1,-1,0,0,0,0)),(12,(0,-1,-1,0,0,0),(0,1,0,-1,-1,0)),(2,(1,1,-1,-1,-1,0),(-1,-1,0,0,0,-1))],((typedRow121++typedRow122)++(typedRow123++typedRow124)))
def typedRow125 : LPoly := [(1,(-1,-1,-1,0,0,-1)),(27,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,0,0,1)),(10,(-1,-1,0,0,0,-1)),(78,(-1,-1,0,0,0,0)),(10,(-1,-1,0,0,0,1)),(4,(-1,-1,0,0,1,-1)),(35,(-1,-1,0,0,1,0)),(4,(-1,-1,0,0,1,1)),(35,(-1,-1,0,1,1,0)),(20,(-1,-1,0,1,1,1)),(9,(-1,-1,1,0,1,0)),(13,(-1,-1,1,1,1,0)),(4,(-1,-1,1,1,1,1)),(-9,(-1,0,-1,0,-1,0)),(3,(-1,0,-1,0,0,-1)),(18,(-1,0,-1,0,0,0)),(3,(-1,0,-1,0,0,1)),(16,(-1,0,-1,1,0,0)),(7,(-1,0,-1,1,0,1))]
def typedRow126 : LPoly := [(1,(-1,0,0,0,-1,-1))]
def SixPartition22R10PLLLRaw : LPoly := (typedRow125++typedRow126)
def typedRow127 : LPoly := [(1,(1,0,0,0,1,1)),(7,(1,0,1,-1,0,-1)),(16,(1,0,1,-1,0,0)),(3,(1,0,1,0,0,-1)),(18,(1,0,1,0,0,0)),(3,(1,0,1,0,0,1)),(-9,(1,0,1,0,1,0)),(4,(1,1,-1,-1,-1,-1)),(13,(1,1,-1,-1,-1,0)),(9,(1,1,-1,0,-1,0)),(20,(1,1,0,-1,-1,-1)),(35,(1,1,0,-1,-1,0)),(4,(1,1,0,0,-1,-1)),(35,(1,1,0,0,-1,0)),(4,(1,1,0,0,-1,1)),(10,(1,1,0,0,0,-1)),(78,(1,1,0,0,0,0)),(10,(1,1,0,0,0,1)),(1,(1,1,1,0,0,-1)),(27,(1,1,1,0,0,0))]
def typedRow128 : LPoly := [(1,(1,1,1,0,0,1))]
def SixPartition22R10PLLLVal : LPoly := (typedRow127++typedRow128)

def typedRow129 : LPoly := [(20,(-1,0,0,0,-1,0)),(1,(-1,0,0,0,-1,1)),(58,(-1,0,0,0,0,-1)),(255,(-1,0,0,0,0,0)),(58,(-1,0,0,0,0,1)),(95,(-1,0,0,1,0,0)),(68,(-1,0,0,1,0,1)),(-4,(-1,0,0,1,1,0)),(-4,(-1,0,0,1,1,1)),(3,(-1,0,1,0,0,-1)),(18,(-1,0,1,0,0,0)),(3,(-1,0,1,0,0,1)),(16,(-1,0,1,1,0,0)),(7,(-1,0,1,1,0,1)),(9,(-1,0,1,1,1,0)),(3,(-1,0,1,1,1,1)),(9,(-1,1,-1,0,-1,0)),(4,(-1,1,0,0,-1,-1)),(35,(-1,1,0,0,-1,0)),(4,(-1,1,0,0,-1,1))]
def typedRow130 : LPoly := [(19,(-1,1,0,1,0,0))]
def SixPartition22R10PLLRRaw : LPoly := (typedRow129++typedRow130)
def typedRow131 : LPoly := [(19,(1,-1,0,-1,0,0)),(4,(1,-1,0,0,1,-1)),(35,(1,-1,0,0,1,0)),(4,(1,-1,0,0,1,1)),(9,(1,-1,1,0,1,0)),(3,(1,0,-1,-1,-1,-1)),(9,(1,0,-1,-1,-1,0)),(7,(1,0,-1,-1,0,-1)),(16,(1,0,-1,-1,0,0)),(3,(1,0,-1,0,0,-1)),(18,(1,0,-1,0,0,0)),(3,(1,0,-1,0,0,1)),(-4,(1,0,0,-1,-1,-1)),(-4,(1,0,0,-1,-1,0)),(68,(1,0,0,-1,0,-1)),(95,(1,0,0,-1,0,0)),(58,(1,0,0,0,0,-1)),(255,(1,0,0,0,0,0)),(58,(1,0,0,0,0,1)),(1,(1,0,0,0,1,-1))]
def typedRow132 : LPoly := [(20,(1,0,0,0,1,0))]
def SixPartition22R10PLLRVal : LPoly := (typedRow131++typedRow132)

def SixPartition22R10PLLRaw : LPoly := SixPartition22R10PLLLRaw++SixPartition22R10PLLRRaw
def typedRow133 : LPoly := [(19,(1,-1,0,-1,0,0)),(4,(1,-1,0,0,1,-1)),(35,(1,-1,0,0,1,0)),(4,(1,-1,0,0,1,1)),(9,(1,-1,1,0,1,0)),(3,(1,0,-1,-1,-1,-1)),(9,(1,0,-1,-1,-1,0)),(7,(1,0,-1,-1,0,-1)),(16,(1,0,-1,-1,0,0)),(3,(1,0,-1,0,0,-1)),(18,(1,0,-1,0,0,0)),(3,(1,0,-1,0,0,1)),(-4,(1,0,0,-1,-1,-1)),(-4,(1,0,0,-1,-1,0)),(68,(1,0,0,-1,0,-1)),(95,(1,0,0,-1,0,0)),(58,(1,0,0,0,0,-1)),(255,(1,0,0,0,0,0)),(58,(1,0,0,0,0,1)),(1,(1,0,0,0,1,-1))]
def typedRow134 : LPoly := [(20,(1,0,0,0,1,0)),(1,(1,0,0,0,1,1)),(7,(1,0,1,-1,0,-1)),(16,(1,0,1,-1,0,0)),(3,(1,0,1,0,0,-1)),(18,(1,0,1,0,0,0)),(3,(1,0,1,0,0,1)),(-9,(1,0,1,0,1,0)),(4,(1,1,-1,-1,-1,-1)),(13,(1,1,-1,-1,-1,0)),(9,(1,1,-1,0,-1,0)),(20,(1,1,0,-1,-1,-1)),(35,(1,1,0,-1,-1,0)),(4,(1,1,0,0,-1,-1)),(35,(1,1,0,0,-1,0)),(4,(1,1,0,0,-1,1)),(10,(1,1,0,0,0,-1)),(78,(1,1,0,0,0,0)),(10,(1,1,0,0,0,1)),(1,(1,1,1,0,0,-1))]
def typedRow135 : LPoly := [(27,(1,1,1,0,0,0)),(1,(1,1,1,0,0,1))]
def SixPartition22R10PLLVal : LPoly := (typedRow133++(typedRow134++typedRow135))

def typedRow136 : LPoly := [(13,(-1,1,0,1,0,1)),(9,(-1,1,1,1,0,0)),(3,(-1,1,1,1,0,1)),(-1,(0,-1,-1,-1,0,-1)),(-4,(0,-1,-1,-1,0,0)),(7,(0,-1,-1,0,0,-1)),(69,(0,-1,-1,0,0,0)),(7,(0,-1,-1,0,0,1)),(-6,(0,-1,0,-1,0,-1)),(-9,(0,-1,0,-1,0,0)),(22,(0,-1,0,0,0,-1)),(154,(0,-1,0,0,0,0)),(22,(0,-1,0,0,0,1)),(48,(0,-1,0,0,1,-1)),(210,(0,-1,0,0,1,0)),(48,(0,-1,0,0,1,1)),(13,(0,-1,0,1,1,0)),(4,(0,-1,0,1,1,1)),(13,(0,-1,1,0,1,-1)),(86,(0,-1,1,0,1,0))]
def typedRow137 : LPoly := [(13,(0,-1,1,0,1,1))]
def SixPartition22R10PLRLRaw : LPoly := (typedRow136++typedRow137)
def typedRow138 : LPoly := [(13,(0,1,-1,0,-1,-1)),(86,(0,1,-1,0,-1,0)),(13,(0,1,-1,0,-1,1)),(4,(0,1,0,-1,-1,-1)),(13,(0,1,0,-1,-1,0)),(48,(0,1,0,0,-1,-1)),(210,(0,1,0,0,-1,0)),(48,(0,1,0,0,-1,1)),(22,(0,1,0,0,0,-1)),(154,(0,1,0,0,0,0)),(22,(0,1,0,0,0,1)),(-9,(0,1,0,1,0,0)),(-6,(0,1,0,1,0,1)),(7,(0,1,1,0,0,-1)),(69,(0,1,1,0,0,0)),(7,(0,1,1,0,0,1)),(-4,(0,1,1,1,0,0)),(-1,(0,1,1,1,0,1)),(3,(1,-1,-1,-1,0,-1)),(9,(1,-1,-1,-1,0,0))]
def typedRow139 : LPoly := [(13,(1,-1,0,-1,0,-1))]
def SixPartition22R10PLRLVal : LPoly := (typedRow138++typedRow139)

def typedRow140 : LPoly := [(3,(0,-1,1,1,1,0)),(-1,(0,0,-1,-1,-1,-1)),(-7,(0,0,-1,-1,-1,0)),(1,(0,0,-1,-1,0,-1)),(4,(0,0,-1,-1,0,0)),(-3,(0,0,-1,0,-1,-1)),(-21,(0,0,-1,0,-1,0)),(-3,(0,0,-1,0,-1,1)),(41,(0,0,-1,0,0,-1)),(239,(0,0,-1,0,0,0)),(41,(0,0,-1,0,0,1)),(4,(0,0,-1,1,0,0)),(1,(0,0,-1,1,0,1)),(3,(0,0,0,-1,-1,-1)),(9,(0,0,0,-1,-1,0)),(23,(0,0,0,-1,0,-1)),(38,(0,0,0,-1,0,0)),(7,(0,0,0,0,-1,-1)),(44,(0,0,0,0,-1,0)),(7,(0,0,0,0,-1,1))]
def typedRow141 : LPoly := [(404,(0,0,0,0,0,-1))]
def SixPartition22R10PLRRRaw : LPoly := (typedRow140++typedRow141)
def typedRow142 : LPoly := [(404,(0,0,0,0,0,1)),(7,(0,0,0,0,1,-1)),(44,(0,0,0,0,1,0)),(7,(0,0,0,0,1,1)),(38,(0,0,0,1,0,0)),(23,(0,0,0,1,0,1)),(9,(0,0,0,1,1,0)),(3,(0,0,0,1,1,1)),(1,(0,0,1,-1,0,-1)),(4,(0,0,1,-1,0,0)),(41,(0,0,1,0,0,-1)),(239,(0,0,1,0,0,0)),(41,(0,0,1,0,0,1)),(-3,(0,0,1,0,1,-1)),(-21,(0,0,1,0,1,0)),(-3,(0,0,1,0,1,1)),(4,(0,0,1,1,0,0)),(1,(0,0,1,1,0,1)),(-7,(0,0,1,1,1,0)),(-1,(0,0,1,1,1,1))]
def typedRow143 : LPoly := [(3,(0,1,-1,-1,-1,0))]
def SixPartition22R10PLRRVal : LPoly := (typedRow142++typedRow143)

def SixPartition22R10PLRRaw : LPoly := SixPartition22R10PLRLRaw++SixPartition22R10PLRRRaw
def typedRow144 : LPoly := [(404,(0,0,0,0,0,1)),(7,(0,0,0,0,1,-1)),(44,(0,0,0,0,1,0)),(7,(0,0,0,0,1,1)),(38,(0,0,0,1,0,0)),(23,(0,0,0,1,0,1)),(9,(0,0,0,1,1,0)),(3,(0,0,0,1,1,1)),(1,(0,0,1,-1,0,-1)),(4,(0,0,1,-1,0,0)),(41,(0,0,1,0,0,-1)),(239,(0,0,1,0,0,0)),(41,(0,0,1,0,0,1)),(-3,(0,0,1,0,1,-1)),(-21,(0,0,1,0,1,0)),(-3,(0,0,1,0,1,1)),(4,(0,0,1,1,0,0)),(1,(0,0,1,1,0,1)),(-7,(0,0,1,1,1,0)),(-1,(0,0,1,1,1,1))]
def typedRow145 : LPoly := [(3,(0,1,-1,-1,-1,0)),(13,(0,1,-1,0,-1,-1)),(86,(0,1,-1,0,-1,0)),(13,(0,1,-1,0,-1,1)),(4,(0,1,0,-1,-1,-1)),(13,(0,1,0,-1,-1,0)),(48,(0,1,0,0,-1,-1)),(210,(0,1,0,0,-1,0)),(48,(0,1,0,0,-1,1)),(22,(0,1,0,0,0,-1)),(154,(0,1,0,0,0,0)),(22,(0,1,0,0,0,1)),(-9,(0,1,0,1,0,0)),(-6,(0,1,0,1,0,1)),(7,(0,1,1,0,0,-1)),(69,(0,1,1,0,0,0)),(7,(0,1,1,0,0,1)),(-4,(0,1,1,1,0,0)),(-1,(0,1,1,1,0,1)),(3,(1,-1,-1,-1,0,-1))]
def typedRow146 : LPoly := [(9,(1,-1,-1,-1,0,0)),(13,(1,-1,0,-1,0,-1))]
def SixPartition22R10PLRVal : LPoly := (typedRow144++(typedRow145++typedRow146))

def SixPartition22R10PLRaw : LPoly := SixPartition22R10PLLRaw++SixPartition22R10PLRRaw
def typedRow147 : LPoly := [(404,(0,0,0,0,0,1)),(7,(0,0,0,0,1,-1)),(44,(0,0,0,0,1,0)),(7,(0,0,0,0,1,1)),(38,(0,0,0,1,0,0)),(23,(0,0,0,1,0,1)),(9,(0,0,0,1,1,0)),(3,(0,0,0,1,1,1)),(1,(0,0,1,-1,0,-1)),(4,(0,0,1,-1,0,0)),(41,(0,0,1,0,0,-1)),(239,(0,0,1,0,0,0)),(41,(0,0,1,0,0,1)),(-3,(0,0,1,0,1,-1)),(-21,(0,0,1,0,1,0)),(-3,(0,0,1,0,1,1)),(4,(0,0,1,1,0,0)),(1,(0,0,1,1,0,1)),(-7,(0,0,1,1,1,0)),(-1,(0,0,1,1,1,1))]
def typedRow148 : LPoly := [(3,(0,1,-1,-1,-1,0)),(13,(0,1,-1,0,-1,-1)),(86,(0,1,-1,0,-1,0)),(13,(0,1,-1,0,-1,1)),(4,(0,1,0,-1,-1,-1)),(13,(0,1,0,-1,-1,0)),(48,(0,1,0,0,-1,-1)),(210,(0,1,0,0,-1,0)),(48,(0,1,0,0,-1,1)),(22,(0,1,0,0,0,-1)),(154,(0,1,0,0,0,0)),(22,(0,1,0,0,0,1)),(-9,(0,1,0,1,0,0)),(-6,(0,1,0,1,0,1)),(7,(0,1,1,0,0,-1)),(69,(0,1,1,0,0,0)),(7,(0,1,1,0,0,1)),(-4,(0,1,1,1,0,0)),(-1,(0,1,1,1,0,1)),(3,(1,-1,-1,-1,0,-1))]
def typedRow149 : LPoly := [(9,(1,-1,-1,-1,0,0)),(13,(1,-1,0,-1,0,-1)),(19,(1,-1,0,-1,0,0)),(4,(1,-1,0,0,1,-1)),(35,(1,-1,0,0,1,0)),(4,(1,-1,0,0,1,1)),(9,(1,-1,1,0,1,0)),(3,(1,0,-1,-1,-1,-1)),(9,(1,0,-1,-1,-1,0)),(7,(1,0,-1,-1,0,-1)),(16,(1,0,-1,-1,0,0)),(3,(1,0,-1,0,0,-1)),(18,(1,0,-1,0,0,0)),(3,(1,0,-1,0,0,1)),(-4,(1,0,0,-1,-1,-1)),(-4,(1,0,0,-1,-1,0)),(68,(1,0,0,-1,0,-1)),(95,(1,0,0,-1,0,0)),(58,(1,0,0,0,0,-1)),(255,(1,0,0,0,0,0))]
def typedRow150 : LPoly := [(58,(1,0,0,0,0,1)),(1,(1,0,0,0,1,-1)),(20,(1,0,0,0,1,0)),(1,(1,0,0,0,1,1)),(7,(1,0,1,-1,0,-1)),(16,(1,0,1,-1,0,0)),(3,(1,0,1,0,0,-1)),(18,(1,0,1,0,0,0)),(3,(1,0,1,0,0,1)),(-9,(1,0,1,0,1,0)),(4,(1,1,-1,-1,-1,-1)),(13,(1,1,-1,-1,-1,0)),(9,(1,1,-1,0,-1,0)),(20,(1,1,0,-1,-1,-1)),(35,(1,1,0,-1,-1,0)),(4,(1,1,0,0,-1,-1)),(35,(1,1,0,0,-1,0)),(4,(1,1,0,0,-1,1)),(10,(1,1,0,0,0,-1)),(78,(1,1,0,0,0,0))]
def typedRow151 : LPoly := [(10,(1,1,0,0,0,1)),(1,(1,1,1,0,0,-1)),(27,(1,1,1,0,0,0)),(1,(1,1,1,0,0,1))]
def SixPartition22R10PLVal : LPoly := ((typedRow147++typedRow148)++(typedRow149++(typedRow150++typedRow151)))

def typedRow152 : LPoly := [(1784,(0,0,0,0,0,0)),(404,(0,0,0,0,0,1)),(7,(0,0,0,0,1,-1)),(44,(0,0,0,0,1,0)),(7,(0,0,0,0,1,1)),(38,(0,0,0,1,0,0)),(23,(0,0,0,1,0,1)),(9,(0,0,0,1,1,0)),(3,(0,0,0,1,1,1)),(1,(0,0,1,-1,0,-1)),(4,(0,0,1,-1,0,0)),(41,(0,0,1,0,0,-1)),(239,(0,0,1,0,0,0)),(41,(0,0,1,0,0,1)),(-3,(0,0,1,0,1,-1)),(-21,(0,0,1,0,1,0)),(-3,(0,0,1,0,1,1)),(4,(0,0,1,1,0,0)),(1,(0,0,1,1,0,1)),(-7,(0,0,1,1,1,0))]
def typedRow153 : LPoly := [(-1,(0,0,1,1,1,1))]
def SixPartition22R10PRLLRaw : LPoly := (typedRow152++typedRow153)
def SixPartition22R10PRLLVal : LPoly := [(404,(0,0,0,0,0,1)),(7,(0,0,0,0,1,-1)),(44,(0,0,0,0,1,0)),(7,(0,0,0,0,1,1)),(38,(0,0,0,1,0,0)),(23,(0,0,0,1,0,1)),(9,(0,0,0,1,1,0)),(3,(0,0,0,1,1,1)),(1,(0,0,1,-1,0,-1)),(4,(0,0,1,-1,0,0)),(41,(0,0,1,0,0,-1)),(239,(0,0,1,0,0,0)),(41,(0,0,1,0,0,1)),(-3,(0,0,1,0,1,-1)),(-21,(0,0,1,0,1,0)),(-3,(0,0,1,0,1,1)),(4,(0,0,1,1,0,0)),(1,(0,0,1,1,0,1)),(-7,(0,0,1,1,1,0)),(-1,(0,0,1,1,1,1))]

def typedRow154 : LPoly := [(3,(0,1,-1,-1,-1,0)),(13,(0,1,-1,0,-1,-1)),(86,(0,1,-1,0,-1,0)),(13,(0,1,-1,0,-1,1)),(4,(0,1,0,-1,-1,-1)),(13,(0,1,0,-1,-1,0)),(48,(0,1,0,0,-1,-1)),(210,(0,1,0,0,-1,0)),(48,(0,1,0,0,-1,1)),(22,(0,1,0,0,0,-1)),(154,(0,1,0,0,0,0)),(22,(0,1,0,0,0,1)),(-9,(0,1,0,1,0,0)),(-6,(0,1,0,1,0,1)),(7,(0,1,1,0,0,-1)),(69,(0,1,1,0,0,0)),(7,(0,1,1,0,0,1)),(-4,(0,1,1,1,0,0)),(-1,(0,1,1,1,0,1)),(3,(1,-1,-1,-1,0,-1))]
def typedRow155 : LPoly := [(9,(1,-1,-1,-1,0,0))]
def SixPartition22R10PRLRRaw : LPoly := (typedRow154++typedRow155)
def typedRow156 : LPoly := [(3,(0,1,-1,-1,-1,0)),(13,(0,1,-1,0,-1,-1)),(86,(0,1,-1,0,-1,0)),(13,(0,1,-1,0,-1,1)),(4,(0,1,0,-1,-1,-1)),(13,(0,1,0,-1,-1,0)),(48,(0,1,0,0,-1,-1)),(210,(0,1,0,0,-1,0)),(48,(0,1,0,0,-1,1)),(22,(0,1,0,0,0,-1)),(154,(0,1,0,0,0,0)),(22,(0,1,0,0,0,1)),(-9,(0,1,0,1,0,0)),(-6,(0,1,0,1,0,1)),(7,(0,1,1,0,0,-1)),(69,(0,1,1,0,0,0)),(7,(0,1,1,0,0,1)),(-4,(0,1,1,1,0,0)),(-1,(0,1,1,1,0,1)),(3,(1,-1,-1,-1,0,-1))]
def typedRow157 : LPoly := [(9,(1,-1,-1,-1,0,0))]
def SixPartition22R10PRLRVal : LPoly := (typedRow156++typedRow157)

def SixPartition22R10PRLRaw : LPoly := SixPartition22R10PRLLRaw++SixPartition22R10PRLRRaw
def typedRow158 : LPoly := [(404,(0,0,0,0,0,1)),(7,(0,0,0,0,1,-1)),(44,(0,0,0,0,1,0)),(7,(0,0,0,0,1,1)),(38,(0,0,0,1,0,0)),(23,(0,0,0,1,0,1)),(9,(0,0,0,1,1,0)),(3,(0,0,0,1,1,1)),(1,(0,0,1,-1,0,-1)),(4,(0,0,1,-1,0,0)),(41,(0,0,1,0,0,-1)),(239,(0,0,1,0,0,0)),(41,(0,0,1,0,0,1)),(-3,(0,0,1,0,1,-1)),(-21,(0,0,1,0,1,0)),(-3,(0,0,1,0,1,1)),(4,(0,0,1,1,0,0)),(1,(0,0,1,1,0,1)),(-7,(0,0,1,1,1,0)),(-1,(0,0,1,1,1,1))]
def typedRow159 : LPoly := [(3,(0,1,-1,-1,-1,0)),(13,(0,1,-1,0,-1,-1)),(86,(0,1,-1,0,-1,0)),(13,(0,1,-1,0,-1,1)),(4,(0,1,0,-1,-1,-1)),(13,(0,1,0,-1,-1,0)),(48,(0,1,0,0,-1,-1)),(210,(0,1,0,0,-1,0)),(48,(0,1,0,0,-1,1)),(22,(0,1,0,0,0,-1)),(154,(0,1,0,0,0,0)),(22,(0,1,0,0,0,1)),(-9,(0,1,0,1,0,0)),(-6,(0,1,0,1,0,1)),(7,(0,1,1,0,0,-1)),(69,(0,1,1,0,0,0)),(7,(0,1,1,0,0,1)),(-4,(0,1,1,1,0,0)),(-1,(0,1,1,1,0,1)),(3,(1,-1,-1,-1,0,-1))]
def typedRow160 : LPoly := [(9,(1,-1,-1,-1,0,0))]
def SixPartition22R10PRLVal : LPoly := (typedRow158++(typedRow159++typedRow160))

def typedRow161 : LPoly := [(13,(1,-1,0,-1,0,-1)),(19,(1,-1,0,-1,0,0)),(4,(1,-1,0,0,1,-1)),(35,(1,-1,0,0,1,0)),(4,(1,-1,0,0,1,1)),(9,(1,-1,1,0,1,0)),(3,(1,0,-1,-1,-1,-1)),(9,(1,0,-1,-1,-1,0)),(7,(1,0,-1,-1,0,-1)),(16,(1,0,-1,-1,0,0)),(3,(1,0,-1,0,0,-1)),(18,(1,0,-1,0,0,0)),(3,(1,0,-1,0,0,1)),(-4,(1,0,0,-1,-1,-1)),(-4,(1,0,0,-1,-1,0)),(68,(1,0,0,-1,0,-1)),(95,(1,0,0,-1,0,0)),(58,(1,0,0,0,0,-1)),(255,(1,0,0,0,0,0)),(58,(1,0,0,0,0,1))]
def typedRow162 : LPoly := [(1,(1,0,0,0,1,-1))]
def SixPartition22R10PRRLRaw : LPoly := (typedRow161++typedRow162)
def typedRow163 : LPoly := [(13,(1,-1,0,-1,0,-1)),(19,(1,-1,0,-1,0,0)),(4,(1,-1,0,0,1,-1)),(35,(1,-1,0,0,1,0)),(4,(1,-1,0,0,1,1)),(9,(1,-1,1,0,1,0)),(3,(1,0,-1,-1,-1,-1)),(9,(1,0,-1,-1,-1,0)),(7,(1,0,-1,-1,0,-1)),(16,(1,0,-1,-1,0,0)),(3,(1,0,-1,0,0,-1)),(18,(1,0,-1,0,0,0)),(3,(1,0,-1,0,0,1)),(-4,(1,0,0,-1,-1,-1)),(-4,(1,0,0,-1,-1,0)),(68,(1,0,0,-1,0,-1)),(95,(1,0,0,-1,0,0)),(58,(1,0,0,0,0,-1)),(255,(1,0,0,0,0,0)),(58,(1,0,0,0,0,1))]
def typedRow164 : LPoly := [(1,(1,0,0,0,1,-1))]
def SixPartition22R10PRRLVal : LPoly := (typedRow163++typedRow164)

def typedRow165 : LPoly := [(20,(1,0,0,0,1,0)),(1,(1,0,0,0,1,1)),(7,(1,0,1,-1,0,-1)),(16,(1,0,1,-1,0,0)),(3,(1,0,1,0,0,-1)),(18,(1,0,1,0,0,0)),(3,(1,0,1,0,0,1)),(-9,(1,0,1,0,1,0)),(4,(1,1,-1,-1,-1,-1)),(13,(1,1,-1,-1,-1,0)),(9,(1,1,-1,0,-1,0)),(20,(1,1,0,-1,-1,-1)),(35,(1,1,0,-1,-1,0)),(4,(1,1,0,0,-1,-1)),(35,(1,1,0,0,-1,0)),(4,(1,1,0,0,-1,1)),(10,(1,1,0,0,0,-1)),(78,(1,1,0,0,0,0)),(10,(1,1,0,0,0,1)),(1,(1,1,1,0,0,-1))]
def typedRow166 : LPoly := [(27,(1,1,1,0,0,0)),(1,(1,1,1,0,0,1))]
def SixPartition22R10PRRRRaw : LPoly := (typedRow165++typedRow166)
def typedRow167 : LPoly := [(20,(1,0,0,0,1,0)),(1,(1,0,0,0,1,1)),(7,(1,0,1,-1,0,-1)),(16,(1,0,1,-1,0,0)),(3,(1,0,1,0,0,-1)),(18,(1,0,1,0,0,0)),(3,(1,0,1,0,0,1)),(-9,(1,0,1,0,1,0)),(4,(1,1,-1,-1,-1,-1)),(13,(1,1,-1,-1,-1,0)),(9,(1,1,-1,0,-1,0)),(20,(1,1,0,-1,-1,-1)),(35,(1,1,0,-1,-1,0)),(4,(1,1,0,0,-1,-1)),(35,(1,1,0,0,-1,0)),(4,(1,1,0,0,-1,1)),(10,(1,1,0,0,0,-1)),(78,(1,1,0,0,0,0)),(10,(1,1,0,0,0,1)),(1,(1,1,1,0,0,-1))]
def typedRow168 : LPoly := [(27,(1,1,1,0,0,0)),(1,(1,1,1,0,0,1))]
def SixPartition22R10PRRRVal : LPoly := (typedRow167++typedRow168)

def SixPartition22R10PRRRaw : LPoly := SixPartition22R10PRRLRaw++SixPartition22R10PRRRRaw
def typedRow169 : LPoly := [(13,(1,-1,0,-1,0,-1)),(19,(1,-1,0,-1,0,0)),(4,(1,-1,0,0,1,-1)),(35,(1,-1,0,0,1,0)),(4,(1,-1,0,0,1,1)),(9,(1,-1,1,0,1,0)),(3,(1,0,-1,-1,-1,-1)),(9,(1,0,-1,-1,-1,0)),(7,(1,0,-1,-1,0,-1)),(16,(1,0,-1,-1,0,0)),(3,(1,0,-1,0,0,-1)),(18,(1,0,-1,0,0,0)),(3,(1,0,-1,0,0,1)),(-4,(1,0,0,-1,-1,-1)),(-4,(1,0,0,-1,-1,0)),(68,(1,0,0,-1,0,-1)),(95,(1,0,0,-1,0,0)),(58,(1,0,0,0,0,-1)),(255,(1,0,0,0,0,0)),(58,(1,0,0,0,0,1))]
def typedRow170 : LPoly := [(1,(1,0,0,0,1,-1)),(20,(1,0,0,0,1,0)),(1,(1,0,0,0,1,1)),(7,(1,0,1,-1,0,-1)),(16,(1,0,1,-1,0,0)),(3,(1,0,1,0,0,-1)),(18,(1,0,1,0,0,0)),(3,(1,0,1,0,0,1)),(-9,(1,0,1,0,1,0)),(4,(1,1,-1,-1,-1,-1)),(13,(1,1,-1,-1,-1,0)),(9,(1,1,-1,0,-1,0)),(20,(1,1,0,-1,-1,-1)),(35,(1,1,0,-1,-1,0)),(4,(1,1,0,0,-1,-1)),(35,(1,1,0,0,-1,0)),(4,(1,1,0,0,-1,1)),(10,(1,1,0,0,0,-1)),(78,(1,1,0,0,0,0)),(10,(1,1,0,0,0,1))]
def typedRow171 : LPoly := [(1,(1,1,1,0,0,-1)),(27,(1,1,1,0,0,0)),(1,(1,1,1,0,0,1))]
def SixPartition22R10PRRVal : LPoly := (typedRow169++(typedRow170++typedRow171))

def SixPartition22R10PRRaw : LPoly := SixPartition22R10PRLRaw++SixPartition22R10PRRRaw
def typedRow172 : LPoly := [(404,(0,0,0,0,0,1)),(7,(0,0,0,0,1,-1)),(44,(0,0,0,0,1,0)),(7,(0,0,0,0,1,1)),(38,(0,0,0,1,0,0)),(23,(0,0,0,1,0,1)),(9,(0,0,0,1,1,0)),(3,(0,0,0,1,1,1)),(1,(0,0,1,-1,0,-1)),(4,(0,0,1,-1,0,0)),(41,(0,0,1,0,0,-1)),(239,(0,0,1,0,0,0)),(41,(0,0,1,0,0,1)),(-3,(0,0,1,0,1,-1)),(-21,(0,0,1,0,1,0)),(-3,(0,0,1,0,1,1)),(4,(0,0,1,1,0,0)),(1,(0,0,1,1,0,1)),(-7,(0,0,1,1,1,0)),(-1,(0,0,1,1,1,1))]
def typedRow173 : LPoly := [(3,(0,1,-1,-1,-1,0)),(13,(0,1,-1,0,-1,-1)),(86,(0,1,-1,0,-1,0)),(13,(0,1,-1,0,-1,1)),(4,(0,1,0,-1,-1,-1)),(13,(0,1,0,-1,-1,0)),(48,(0,1,0,0,-1,-1)),(210,(0,1,0,0,-1,0)),(48,(0,1,0,0,-1,1)),(22,(0,1,0,0,0,-1)),(154,(0,1,0,0,0,0)),(22,(0,1,0,0,0,1)),(-9,(0,1,0,1,0,0)),(-6,(0,1,0,1,0,1)),(7,(0,1,1,0,0,-1)),(69,(0,1,1,0,0,0)),(7,(0,1,1,0,0,1)),(-4,(0,1,1,1,0,0)),(-1,(0,1,1,1,0,1)),(3,(1,-1,-1,-1,0,-1))]
def typedRow174 : LPoly := [(9,(1,-1,-1,-1,0,0)),(13,(1,-1,0,-1,0,-1)),(19,(1,-1,0,-1,0,0)),(4,(1,-1,0,0,1,-1)),(35,(1,-1,0,0,1,0)),(4,(1,-1,0,0,1,1)),(9,(1,-1,1,0,1,0)),(3,(1,0,-1,-1,-1,-1)),(9,(1,0,-1,-1,-1,0)),(7,(1,0,-1,-1,0,-1)),(16,(1,0,-1,-1,0,0)),(3,(1,0,-1,0,0,-1)),(18,(1,0,-1,0,0,0)),(3,(1,0,-1,0,0,1)),(-4,(1,0,0,-1,-1,-1)),(-4,(1,0,0,-1,-1,0)),(68,(1,0,0,-1,0,-1)),(95,(1,0,0,-1,0,0)),(58,(1,0,0,0,0,-1)),(255,(1,0,0,0,0,0))]
def typedRow175 : LPoly := [(58,(1,0,0,0,0,1)),(1,(1,0,0,0,1,-1)),(20,(1,0,0,0,1,0)),(1,(1,0,0,0,1,1)),(7,(1,0,1,-1,0,-1)),(16,(1,0,1,-1,0,0)),(3,(1,0,1,0,0,-1)),(18,(1,0,1,0,0,0)),(3,(1,0,1,0,0,1)),(-9,(1,0,1,0,1,0)),(4,(1,1,-1,-1,-1,-1)),(13,(1,1,-1,-1,-1,0)),(9,(1,1,-1,0,-1,0)),(20,(1,1,0,-1,-1,-1)),(35,(1,1,0,-1,-1,0)),(4,(1,1,0,0,-1,-1)),(35,(1,1,0,0,-1,0)),(4,(1,1,0,0,-1,1)),(10,(1,1,0,0,0,-1)),(78,(1,1,0,0,0,0))]
def typedRow176 : LPoly := [(10,(1,1,0,0,0,1)),(1,(1,1,1,0,0,-1)),(27,(1,1,1,0,0,0)),(1,(1,1,1,0,0,1))]
def SixPartition22R10PRVal : LPoly := ((typedRow172++typedRow173)++(typedRow174++(typedRow175++typedRow176)))

def SixPartition22R10PRaw : LPoly := SixPartition22R10PLRaw++SixPartition22R10PRRaw
def typedRow177 : LPoly := [(808,(0,0,0,0,0,1)),(14,(0,0,0,0,1,-1)),(88,(0,0,0,0,1,0)),(14,(0,0,0,0,1,1)),(76,(0,0,0,1,0,0)),(46,(0,0,0,1,0,1)),(18,(0,0,0,1,1,0)),(6,(0,0,0,1,1,1)),(2,(0,0,1,-1,0,-1)),(8,(0,0,1,-1,0,0)),(82,(0,0,1,0,0,-1)),(478,(0,0,1,0,0,0)),(82,(0,0,1,0,0,1)),(-6,(0,0,1,0,1,-1)),(-42,(0,0,1,0,1,0)),(-6,(0,0,1,0,1,1)),(8,(0,0,1,1,0,0)),(2,(0,0,1,1,0,1)),(-14,(0,0,1,1,1,0)),(-2,(0,0,1,1,1,1))]
def typedRow178 : LPoly := [(6,(0,1,-1,-1,-1,0)),(26,(0,1,-1,0,-1,-1)),(172,(0,1,-1,0,-1,0)),(26,(0,1,-1,0,-1,1)),(8,(0,1,0,-1,-1,-1)),(26,(0,1,0,-1,-1,0)),(96,(0,1,0,0,-1,-1)),(420,(0,1,0,0,-1,0)),(96,(0,1,0,0,-1,1)),(44,(0,1,0,0,0,-1)),(308,(0,1,0,0,0,0)),(44,(0,1,0,0,0,1)),(-18,(0,1,0,1,0,0)),(-12,(0,1,0,1,0,1)),(14,(0,1,1,0,0,-1)),(138,(0,1,1,0,0,0)),(14,(0,1,1,0,0,1)),(-8,(0,1,1,1,0,0)),(-2,(0,1,1,1,0,1)),(6,(1,-1,-1,-1,0,-1))]
def typedRow179 : LPoly := [(18,(1,-1,-1,-1,0,0)),(26,(1,-1,0,-1,0,-1)),(38,(1,-1,0,-1,0,0)),(8,(1,-1,0,0,1,-1)),(70,(1,-1,0,0,1,0)),(8,(1,-1,0,0,1,1)),(18,(1,-1,1,0,1,0)),(6,(1,0,-1,-1,-1,-1)),(18,(1,0,-1,-1,-1,0)),(14,(1,0,-1,-1,0,-1)),(32,(1,0,-1,-1,0,0)),(6,(1,0,-1,0,0,-1)),(36,(1,0,-1,0,0,0)),(6,(1,0,-1,0,0,1)),(-8,(1,0,0,-1,-1,-1)),(-8,(1,0,0,-1,-1,0)),(136,(1,0,0,-1,0,-1)),(190,(1,0,0,-1,0,0)),(116,(1,0,0,0,0,-1)),(510,(1,0,0,0,0,0))]
def typedRow180 : LPoly := [(116,(1,0,0,0,0,1)),(2,(1,0,0,0,1,-1)),(40,(1,0,0,0,1,0)),(2,(1,0,0,0,1,1)),(14,(1,0,1,-1,0,-1)),(32,(1,0,1,-1,0,0)),(6,(1,0,1,0,0,-1)),(36,(1,0,1,0,0,0)),(6,(1,0,1,0,0,1)),(-18,(1,0,1,0,1,0)),(8,(1,1,-1,-1,-1,-1)),(26,(1,1,-1,-1,-1,0)),(18,(1,1,-1,0,-1,0)),(40,(1,1,0,-1,-1,-1)),(70,(1,1,0,-1,-1,0)),(8,(1,1,0,0,-1,-1)),(70,(1,1,0,0,-1,0)),(8,(1,1,0,0,-1,1)),(20,(1,1,0,0,0,-1)),(156,(1,1,0,0,0,0))]
def typedRow181 : LPoly := [(20,(1,1,0,0,0,1)),(2,(1,1,1,0,0,-1)),(54,(1,1,1,0,0,0)),(2,(1,1,1,0,0,1))]
def SixPartition22R10PVal : LPoly := ((typedRow177++typedRow178)++(typedRow179++(typedRow180++typedRow181)))

def typedRow182 : LPoly := [(16,(1,1,0,-1,-1,0)),(16,(0,-1,0,0,0,0)),(-8,(1,0,0,-1,-1,0)),(16,(1,1,0,-1,-1,-1)),(16,(0,-1,0,0,0,0)),(-8,(1,0,0,-1,-1,-1)),(12,(0,1,0,0,-1,1)),(12,(0,-1,-1,0,0,0)),(-6,(0,0,-1,0,-1,1)),(84,(0,1,-1,0,-1,0)),(84,(0,-1,0,0,0,0)),(-42,(0,0,-1,0,-1,0)),(12,(0,1,0,0,-1,-1)),(12,(0,-1,-1,0,0,0)),(-6,(0,0,-1,0,-1,-1)),(36,(0,-1,0,0,0,0)),(36,(0,0,0,-1,0,0)),(-18,(0,-1,0,-1,0,0)),(24,(0,-1,0,0,0,0)),(24,(0,0,0,-1,0,-1))]
def typedRow183 : LPoly := [(-12,(0,-1,0,-1,0,-1)),(36,(0,1,-1,0,-1,0)),(36,(-1,-1,0,0,0,0)),(-18,(-1,0,-1,0,-1,0)),(16,(1,0,-1,-1,0,0)),(16,(-1,-1,0,0,0,0)),(-8,(0,-1,-1,-1,0,0))]
def SixPartition22R10QLLRaw : LPoly := (typedRow182++typedRow183)
def SixPartition22R10QLLVal : LPoly := [(36,(0,0,0,1,0,0)),(24,(0,0,0,1,0,1)),(-6,(0,0,1,0,1,-1)),(-42,(0,0,1,0,1,0)),(-6,(0,0,1,0,1,1)),(120,(0,1,-1,0,-1,0)),(12,(0,1,0,0,-1,-1)),(12,(0,1,0,0,-1,1)),(176,(0,1,0,0,0,0)),(-18,(0,1,0,1,0,0)),(-12,(0,1,0,1,0,1)),(24,(0,1,1,0,0,0)),(-8,(0,1,1,1,0,0)),(16,(1,0,-1,-1,0,0)),(-8,(1,0,0,-1,-1,-1)),(-8,(1,0,0,-1,-1,0)),(-18,(1,0,1,0,1,0)),(16,(1,1,0,-1,-1,-1)),(16,(1,1,0,-1,-1,0)),(52,(1,1,0,0,0,0))]

def typedRow184 : LPoly := [(4,(1,0,-1,-1,0,-1)),(4,(-1,-1,0,0,0,0)),(-2,(0,-1,-1,-1,0,-1)),(4,(1,1,-1,-1,-1,0)),(4,(-1,-1,0,0,0,0)),(-2,(0,0,-1,-1,-1,0)),(24,(0,-1,-1,0,0,0)),(24,(0,1,0,-1,-1,0)),(-12,(0,0,-1,-1,-1,0)),(4,(1,1,-1,-1,-1,0)),(4,(-1,-1,0,0,0,-1)),(-2,(0,0,-1,-1,-1,-1)),(808,(0,0,0,0,0,-1)),(84,(0,1,0,0,-1,1)),(420,(0,1,0,0,-1,0)),(84,(0,1,0,0,-1,-1)),(190,(1,0,0,-1,0,0)),(136,(1,0,0,-1,0,-1)),(54,(1,1,0,-1,-1,0)),(24,(1,1,0,-1,-1,-1))]
def typedRow185 : LPoly := [(14,(-1,0,-1,1,0,1)),(32,(-1,0,-1,1,0,0)),(82,(0,0,-1,0,0,1)),(478,(0,0,-1,0,0,0)),(82,(0,0,-1,0,0,-1)),(26,(0,1,-1,0,-1,1)),(52,(0,1,-1,0,-1,0)),(26,(0,1,-1,0,-1,-1))]
def SixPartition22R10QLRRaw : LPoly := (typedRow184++typedRow185)
def typedRow186 : LPoly := [(808,(0,0,0,0,0,1)),(82,(0,0,1,0,0,-1)),(478,(0,0,1,0,0,0)),(82,(0,0,1,0,0,1)),(-14,(0,0,1,1,1,0)),(-2,(0,0,1,1,1,1)),(26,(0,1,-1,0,-1,-1)),(52,(0,1,-1,0,-1,0)),(26,(0,1,-1,0,-1,1)),(24,(0,1,0,-1,-1,0)),(84,(0,1,0,0,-1,-1)),(420,(0,1,0,0,-1,0)),(84,(0,1,0,0,-1,1)),(24,(0,1,1,0,0,0)),(-2,(0,1,1,1,0,1)),(4,(1,0,-1,-1,0,-1)),(136,(1,0,0,-1,0,-1)),(190,(1,0,0,-1,0,0)),(14,(1,0,1,-1,0,-1)),(32,(1,0,1,-1,0,0))]
def typedRow187 : LPoly := [(8,(1,1,-1,-1,-1,0)),(24,(1,1,0,-1,-1,-1)),(54,(1,1,0,-1,-1,0)),(8,(1,1,0,0,0,0)),(4,(1,1,0,0,0,1))]
def SixPartition22R10QLRVal : LPoly := (typedRow186++typedRow187)

def SixPartition22R10QLRaw : LPoly := SixPartition22R10QLLRaw++SixPartition22R10QLRRaw
def typedRow188 : LPoly := [(808,(0,0,0,0,0,1)),(36,(0,0,0,1,0,0)),(24,(0,0,0,1,0,1)),(82,(0,0,1,0,0,-1)),(478,(0,0,1,0,0,0)),(82,(0,0,1,0,0,1)),(-6,(0,0,1,0,1,-1)),(-42,(0,0,1,0,1,0)),(-6,(0,0,1,0,1,1)),(-14,(0,0,1,1,1,0)),(-2,(0,0,1,1,1,1)),(26,(0,1,-1,0,-1,-1)),(172,(0,1,-1,0,-1,0)),(26,(0,1,-1,0,-1,1)),(24,(0,1,0,-1,-1,0)),(96,(0,1,0,0,-1,-1)),(420,(0,1,0,0,-1,0)),(96,(0,1,0,0,-1,1)),(176,(0,1,0,0,0,0)),(-18,(0,1,0,1,0,0))]
def typedRow189 : LPoly := [(-12,(0,1,0,1,0,1)),(48,(0,1,1,0,0,0)),(-8,(0,1,1,1,0,0)),(-2,(0,1,1,1,0,1)),(4,(1,0,-1,-1,0,-1)),(16,(1,0,-1,-1,0,0)),(-8,(1,0,0,-1,-1,-1)),(-8,(1,0,0,-1,-1,0)),(136,(1,0,0,-1,0,-1)),(190,(1,0,0,-1,0,0)),(14,(1,0,1,-1,0,-1)),(32,(1,0,1,-1,0,0)),(-18,(1,0,1,0,1,0)),(8,(1,1,-1,-1,-1,0)),(40,(1,1,0,-1,-1,-1)),(70,(1,1,0,-1,-1,0)),(60,(1,1,0,0,0,0)),(4,(1,1,0,0,0,1))]
def SixPartition22R10QLVal : LPoly := (typedRow188++typedRow189)

def typedRow190 : LPoly := [(16,(1,0,-1,-1,0,0)),(10,(1,0,-1,-1,0,-1)),(18,(1,1,-1,-1,-1,0)),(8,(1,1,-1,-1,-1,-1)),(44,(0,-1,0,0,0,1)),(132,(0,-1,0,0,0,0)),(44,(0,-1,0,0,0,-1)),(14,(0,0,0,0,-1,1)),(88,(0,0,0,0,-1,0)),(14,(0,0,0,0,-1,-1)),(38,(1,-1,0,-1,0,0)),(26,(1,-1,0,-1,0,-1)),(14,(0,-1,-1,0,0,1)),(90,(0,-1,-1,0,0,0)),(14,(0,-1,-1,0,0,-1)),(18,(1,-1,-1,-1,0,0)),(6,(1,-1,-1,-1,0,-1)),(18,(1,0,-1,-1,-1,0)),(6,(1,0,-1,-1,-1,-1)),(18,(-1,-1,1,0,1,0))]
def typedRow191 : LPoly := [(6,(-1,0,1,0,0,1)),(36,(-1,0,1,0,0,0)),(6,(-1,0,1,0,0,-1)),(8,(0,0,1,-1,0,0)),(2,(0,0,1,-1,0,-1)),(8,(-1,-1,0,0,1,1)),(70,(-1,-1,0,0,1,0)),(8,(-1,-1,0,0,1,-1))]
def SixPartition22R10QRLRaw : LPoly := (typedRow190++typedRow191)
def typedRow192 : LPoly := [(14,(0,0,0,0,1,-1)),(88,(0,0,0,0,1,0)),(14,(0,0,0,0,1,1)),(2,(0,0,1,-1,0,-1)),(8,(0,0,1,-1,0,0)),(44,(0,1,0,0,0,-1)),(132,(0,1,0,0,0,0)),(44,(0,1,0,0,0,1)),(14,(0,1,1,0,0,-1)),(90,(0,1,1,0,0,0)),(14,(0,1,1,0,0,1)),(6,(1,-1,-1,-1,0,-1)),(18,(1,-1,-1,-1,0,0)),(26,(1,-1,0,-1,0,-1)),(38,(1,-1,0,-1,0,0)),(6,(1,0,-1,-1,-1,-1)),(18,(1,0,-1,-1,-1,0)),(10,(1,0,-1,-1,0,-1)),(16,(1,0,-1,-1,0,0)),(6,(1,0,-1,0,0,-1))]
def typedRow193 : LPoly := [(36,(1,0,-1,0,0,0)),(6,(1,0,-1,0,0,1)),(8,(1,1,-1,-1,-1,-1)),(18,(1,1,-1,-1,-1,0)),(18,(1,1,-1,0,-1,0)),(8,(1,1,0,0,-1,-1)),(70,(1,1,0,0,-1,0)),(8,(1,1,0,0,-1,1))]
def SixPartition22R10QRLVal : LPoly := (typedRow192++typedRow193)

def typedRow194 : LPoly := [(116,(-1,0,0,0,0,1)),(510,(-1,0,0,0,0,0)),(116,(-1,0,0,0,0,-1)),(8,(-1,1,0,0,-1,1)),(70,(-1,1,0,0,-1,0)),(8,(-1,1,0,0,-1,-1)),(40,(0,0,0,-1,0,0)),(22,(0,0,0,-1,0,-1)),(2,(0,1,0,-1,-1,0)),(8,(0,1,0,-1,-1,-1)),(6,(-1,0,-1,0,0,1)),(36,(-1,0,-1,0,0,0)),(6,(-1,0,-1,0,0,-1)),(18,(-1,1,-1,0,-1,0)),(8,(0,0,-1,-1,0,0)),(2,(0,0,-1,-1,0,-1)),(6,(0,1,-1,-1,-1,0)),(20,(-1,-1,0,0,0,1)),(96,(-1,-1,0,0,0,0)),(16,(-1,-1,0,0,0,-1))]
def typedRow195 : LPoly := [(2,(-1,0,0,0,-1,1)),(40,(-1,0,0,0,-1,0)),(2,(-1,0,0,0,-1,-1)),(18,(0,0,0,-1,-1,0)),(6,(0,0,0,-1,-1,-1)),(2,(-1,-1,-1,0,0,1)),(54,(-1,-1,-1,0,0,0)),(2,(-1,-1,-1,0,0,-1))]
def SixPartition22R10QRRRaw : LPoly := (typedRow194++typedRow195)
def typedRow196 : LPoly := [(40,(0,0,0,1,0,0)),(22,(0,0,0,1,0,1)),(18,(0,0,0,1,1,0)),(6,(0,0,0,1,1,1)),(8,(0,0,1,1,0,0)),(2,(0,0,1,1,0,1)),(6,(0,1,-1,-1,-1,0)),(8,(0,1,0,-1,-1,-1)),(2,(0,1,0,-1,-1,0)),(8,(1,-1,0,0,1,-1)),(70,(1,-1,0,0,1,0)),(8,(1,-1,0,0,1,1)),(18,(1,-1,1,0,1,0)),(116,(1,0,0,0,0,-1)),(510,(1,0,0,0,0,0)),(116,(1,0,0,0,0,1)),(2,(1,0,0,0,1,-1)),(40,(1,0,0,0,1,0)),(2,(1,0,0,0,1,1)),(6,(1,0,1,0,0,-1))]
def typedRow197 : LPoly := [(36,(1,0,1,0,0,0)),(6,(1,0,1,0,0,1)),(20,(1,1,0,0,0,-1)),(96,(1,1,0,0,0,0)),(16,(1,1,0,0,0,1)),(2,(1,1,1,0,0,-1)),(54,(1,1,1,0,0,0)),(2,(1,1,1,0,0,1))]
def SixPartition22R10QRRVal : LPoly := (typedRow196++typedRow197)

def SixPartition22R10QRRaw : LPoly := SixPartition22R10QRLRaw++SixPartition22R10QRRRaw
def typedRow198 : LPoly := [(14,(0,0,0,0,1,-1)),(88,(0,0,0,0,1,0)),(14,(0,0,0,0,1,1)),(40,(0,0,0,1,0,0)),(22,(0,0,0,1,0,1)),(18,(0,0,0,1,1,0)),(6,(0,0,0,1,1,1)),(2,(0,0,1,-1,0,-1)),(8,(0,0,1,-1,0,0)),(8,(0,0,1,1,0,0)),(2,(0,0,1,1,0,1)),(6,(0,1,-1,-1,-1,0)),(8,(0,1,0,-1,-1,-1)),(2,(0,1,0,-1,-1,0)),(44,(0,1,0,0,0,-1)),(132,(0,1,0,0,0,0)),(44,(0,1,0,0,0,1)),(14,(0,1,1,0,0,-1)),(90,(0,1,1,0,0,0)),(14,(0,1,1,0,0,1))]
def typedRow199 : LPoly := [(6,(1,-1,-1,-1,0,-1)),(18,(1,-1,-1,-1,0,0)),(26,(1,-1,0,-1,0,-1)),(38,(1,-1,0,-1,0,0)),(8,(1,-1,0,0,1,-1)),(70,(1,-1,0,0,1,0)),(8,(1,-1,0,0,1,1)),(18,(1,-1,1,0,1,0)),(6,(1,0,-1,-1,-1,-1)),(18,(1,0,-1,-1,-1,0)),(10,(1,0,-1,-1,0,-1)),(16,(1,0,-1,-1,0,0)),(6,(1,0,-1,0,0,-1)),(36,(1,0,-1,0,0,0)),(6,(1,0,-1,0,0,1)),(116,(1,0,0,0,0,-1)),(510,(1,0,0,0,0,0)),(116,(1,0,0,0,0,1)),(2,(1,0,0,0,1,-1)),(40,(1,0,0,0,1,0))]
def typedRow200 : LPoly := [(2,(1,0,0,0,1,1)),(6,(1,0,1,0,0,-1)),(36,(1,0,1,0,0,0)),(6,(1,0,1,0,0,1)),(8,(1,1,-1,-1,-1,-1)),(18,(1,1,-1,-1,-1,0)),(18,(1,1,-1,0,-1,0)),(8,(1,1,0,0,-1,-1)),(70,(1,1,0,0,-1,0)),(8,(1,1,0,0,-1,1)),(20,(1,1,0,0,0,-1)),(96,(1,1,0,0,0,0)),(16,(1,1,0,0,0,1)),(2,(1,1,1,0,0,-1)),(54,(1,1,1,0,0,0)),(2,(1,1,1,0,0,1))]
def SixPartition22R10QRVal : LPoly := (typedRow198++(typedRow199++typedRow200))

def SixPartition22R10QRaw : LPoly := SixPartition22R10QLRaw++SixPartition22R10QRRaw
def typedRow201 : LPoly := [(808,(0,0,0,0,0,1)),(14,(0,0,0,0,1,-1)),(88,(0,0,0,0,1,0)),(14,(0,0,0,0,1,1)),(76,(0,0,0,1,0,0)),(46,(0,0,0,1,0,1)),(18,(0,0,0,1,1,0)),(6,(0,0,0,1,1,1)),(2,(0,0,1,-1,0,-1)),(8,(0,0,1,-1,0,0)),(82,(0,0,1,0,0,-1)),(478,(0,0,1,0,0,0)),(82,(0,0,1,0,0,1)),(-6,(0,0,1,0,1,-1)),(-42,(0,0,1,0,1,0)),(-6,(0,0,1,0,1,1)),(8,(0,0,1,1,0,0)),(2,(0,0,1,1,0,1)),(-14,(0,0,1,1,1,0)),(-2,(0,0,1,1,1,1))]
def typedRow202 : LPoly := [(6,(0,1,-1,-1,-1,0)),(26,(0,1,-1,0,-1,-1)),(172,(0,1,-1,0,-1,0)),(26,(0,1,-1,0,-1,1)),(8,(0,1,0,-1,-1,-1)),(26,(0,1,0,-1,-1,0)),(96,(0,1,0,0,-1,-1)),(420,(0,1,0,0,-1,0)),(96,(0,1,0,0,-1,1)),(44,(0,1,0,0,0,-1)),(308,(0,1,0,0,0,0)),(44,(0,1,0,0,0,1)),(-18,(0,1,0,1,0,0)),(-12,(0,1,0,1,0,1)),(14,(0,1,1,0,0,-1)),(138,(0,1,1,0,0,0)),(14,(0,1,1,0,0,1)),(-8,(0,1,1,1,0,0)),(-2,(0,1,1,1,0,1)),(6,(1,-1,-1,-1,0,-1))]
def typedRow203 : LPoly := [(18,(1,-1,-1,-1,0,0)),(26,(1,-1,0,-1,0,-1)),(38,(1,-1,0,-1,0,0)),(8,(1,-1,0,0,1,-1)),(70,(1,-1,0,0,1,0)),(8,(1,-1,0,0,1,1)),(18,(1,-1,1,0,1,0)),(6,(1,0,-1,-1,-1,-1)),(18,(1,0,-1,-1,-1,0)),(14,(1,0,-1,-1,0,-1)),(32,(1,0,-1,-1,0,0)),(6,(1,0,-1,0,0,-1)),(36,(1,0,-1,0,0,0)),(6,(1,0,-1,0,0,1)),(-8,(1,0,0,-1,-1,-1)),(-8,(1,0,0,-1,-1,0)),(136,(1,0,0,-1,0,-1)),(190,(1,0,0,-1,0,0)),(116,(1,0,0,0,0,-1)),(510,(1,0,0,0,0,0))]
def typedRow204 : LPoly := [(116,(1,0,0,0,0,1)),(2,(1,0,0,0,1,-1)),(40,(1,0,0,0,1,0)),(2,(1,0,0,0,1,1)),(14,(1,0,1,-1,0,-1)),(32,(1,0,1,-1,0,0)),(6,(1,0,1,0,0,-1)),(36,(1,0,1,0,0,0)),(6,(1,0,1,0,0,1)),(-18,(1,0,1,0,1,0)),(8,(1,1,-1,-1,-1,-1)),(26,(1,1,-1,-1,-1,0)),(18,(1,1,-1,0,-1,0)),(40,(1,1,0,-1,-1,-1)),(70,(1,1,0,-1,-1,0)),(8,(1,1,0,0,-1,-1)),(70,(1,1,0,0,-1,0)),(8,(1,1,0,0,-1,1)),(20,(1,1,0,0,0,-1)),(156,(1,1,0,0,0,0))]
def typedRow205 : LPoly := [(20,(1,1,0,0,0,1)),(2,(1,1,1,0,0,-1)),(54,(1,1,1,0,0,0)),(2,(1,1,1,0,0,1))]
def SixPartition22R10QVal : LPoly := ((typedRow201++typedRow202)++(typedRow203++(typedRow204++typedRow205)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R10PLLLEq : normGapFuel 166 SixPartition22R10PLLLRaw = SixPartition22R10PLLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R10PLLREq : normGapFuel 166 SixPartition22R10PLLRRaw = SixPartition22R10PLLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R10PLLEq : normGapFuel 167 SixPartition22R10PLLRaw = SixPartition22R10PLLVal := by
  change addLP (normGapFuel 166 SixPartition22R10PLLLRaw) (normGapFuel 166 SixPartition22R10PLLRRaw) = SixPartition22R10PLLVal
  rw [SixPartition22R10PLLLEq,SixPartition22R10PLLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R10PLRLEq : normGapFuel 166 SixPartition22R10PLRLRaw = SixPartition22R10PLRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R10PLRREq : normGapFuel 166 SixPartition22R10PLRRRaw = SixPartition22R10PLRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R10PLREq : normGapFuel 167 SixPartition22R10PLRRaw = SixPartition22R10PLRVal := by
  change addLP (normGapFuel 166 SixPartition22R10PLRLRaw) (normGapFuel 166 SixPartition22R10PLRRRaw) = SixPartition22R10PLRVal
  rw [SixPartition22R10PLRLEq,SixPartition22R10PLRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R10PLEq : normGapFuel 168 SixPartition22R10PLRaw = SixPartition22R10PLVal := by
  change addLP (normGapFuel 167 SixPartition22R10PLLRaw) (normGapFuel 167 SixPartition22R10PLRRaw) = SixPartition22R10PLVal
  rw [SixPartition22R10PLLEq,SixPartition22R10PLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R10PRLLEq : normGapFuel 166 SixPartition22R10PRLLRaw = SixPartition22R10PRLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R10PRLREq : normGapFuel 166 SixPartition22R10PRLRRaw = SixPartition22R10PRLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R10PRLEq : normGapFuel 167 SixPartition22R10PRLRaw = SixPartition22R10PRLVal := by
  change addLP (normGapFuel 166 SixPartition22R10PRLLRaw) (normGapFuel 166 SixPartition22R10PRLRRaw) = SixPartition22R10PRLVal
  rw [SixPartition22R10PRLLEq,SixPartition22R10PRLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R10PRRLEq : normGapFuel 166 SixPartition22R10PRRLRaw = SixPartition22R10PRRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R10PRRREq : normGapFuel 166 SixPartition22R10PRRRRaw = SixPartition22R10PRRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R10PRREq : normGapFuel 167 SixPartition22R10PRRRaw = SixPartition22R10PRRVal := by
  change addLP (normGapFuel 166 SixPartition22R10PRRLRaw) (normGapFuel 166 SixPartition22R10PRRRRaw) = SixPartition22R10PRRVal
  rw [SixPartition22R10PRRLEq,SixPartition22R10PRRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R10PREq : normGapFuel 168 SixPartition22R10PRRaw = SixPartition22R10PRVal := by
  change addLP (normGapFuel 167 SixPartition22R10PRLRaw) (normGapFuel 167 SixPartition22R10PRRRaw) = SixPartition22R10PRVal
  rw [SixPartition22R10PRLEq,SixPartition22R10PRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R10PEq : normGapFuel 169 SixPartition22R10PRaw = SixPartition22R10PVal := by
  change addLP (normGapFuel 168 SixPartition22R10PLRaw) (normGapFuel 168 SixPartition22R10PRRaw) = SixPartition22R10PVal
  rw [SixPartition22R10PLEq,SixPartition22R10PREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R10QLLEq : normGapFuel 109 SixPartition22R10QLLRaw = SixPartition22R10QLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R10QLREq : normGapFuel 109 SixPartition22R10QLRRaw = SixPartition22R10QLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R10QLEq : normGapFuel 110 SixPartition22R10QLRaw = SixPartition22R10QLVal := by
  change addLP (normGapFuel 109 SixPartition22R10QLLRaw) (normGapFuel 109 SixPartition22R10QLRRaw) = SixPartition22R10QLVal
  rw [SixPartition22R10QLLEq,SixPartition22R10QLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R10QRLEq : normGapFuel 109 SixPartition22R10QRLRaw = SixPartition22R10QRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R10QRREq : normGapFuel 109 SixPartition22R10QRRRaw = SixPartition22R10QRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R10QREq : normGapFuel 110 SixPartition22R10QRRaw = SixPartition22R10QRVal := by
  change addLP (normGapFuel 109 SixPartition22R10QRLRaw) (normGapFuel 109 SixPartition22R10QRRRaw) = SixPartition22R10QRVal
  rw [SixPartition22R10QRLEq,SixPartition22R10QRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R10QEq : normGapFuel 111 SixPartition22R10QRaw = SixPartition22R10QVal := by
  change addLP (normGapFuel 110 SixPartition22R10QLRaw) (normGapFuel 110 SixPartition22R10QRRaw) = SixPartition22R10QVal
  rw [SixPartition22R10QLEq,SixPartition22R10QREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap22CompRow10 : normGapLP SixGap22Row10=normGapLP (compLP SixGap22CertRow10.1 SixGap22CertRow10.2) := by
  change normGapFuel 169 SixPartition22R10PRaw=normGapFuel 111 SixPartition22R10QRaw
  rw [SixPartition22R10PEq,SixPartition22R10QEq]
  rfl

def typedRow206 : LPoly := [(2,(-1,-1,-1,0,0,-1)),(7,(-1,-1,-1,0,0,0)),(2,(-1,-1,-1,0,0,1)),(4,(-1,-1,0,0,0,-1)),(11,(-1,-1,0,0,0,0)),(4,(-1,-1,0,0,0,1)),(3,(-1,-1,0,0,1,-1)),(6,(-1,-1,0,0,1,0)),(3,(-1,-1,0,0,1,1)),(5,(-1,-1,0,1,1,0)),(5,(-1,-1,0,1,1,1)),(1,(-1,-1,1,0,1,-1)),(2,(-1,-1,1,0,1,0)),(1,(-1,-1,1,0,1,1)),(3,(-1,-1,1,1,1,0)),(3,(-1,-1,1,1,1,1)),(-1,(-1,0,-1,0,-1,-1)),(-2,(-1,0,-1,0,-1,0)),(-1,(-1,0,-1,0,-1,1)),(1,(-1,0,-1,0,0,-1))]
def typedRow207 : LPoly := [(2,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,0,1)),(3,(-1,0,-1,1,0,0)),(3,(-1,0,-1,1,0,1)),(2,(-1,0,0,0,-1,-1)),(4,(-1,0,0,0,-1,0)),(2,(-1,0,0,0,-1,1)),(10,(-1,0,0,0,0,-1)),(23,(-1,0,0,0,0,0)),(10,(-1,0,0,0,0,1)),(9,(-1,0,0,1,0,0)),(9,(-1,0,0,1,0,1)),(1,(-1,0,1,0,0,-1)),(2,(-1,0,1,0,0,0)),(1,(-1,0,1,0,0,1)),(3,(-1,0,1,1,0,0)),(3,(-1,0,1,1,0,1)),(2,(-1,0,1,1,1,0)),(2,(-1,0,1,1,1,1)),(1,(-1,1,-1,0,-1,-1))]
def typedRow208 : LPoly := [(2,(-1,1,-1,0,-1,0)),(1,(-1,1,-1,0,-1,1)),(3,(-1,1,0,0,-1,-1)),(6,(-1,1,0,0,-1,0)),(3,(-1,1,0,0,-1,1)),(2,(-1,1,0,1,0,0)),(2,(-1,1,0,1,0,1)),(2,(-1,1,1,1,0,0)),(2,(-1,1,1,1,0,1)),(-1,(0,-1,-1,-1,0,-1)),(-1,(0,-1,-1,-1,0,0)),(2,(0,-1,-1,0,0,-1)),(9,(0,-1,-1,0,0,0)),(2,(0,-1,-1,0,0,1)),(-1,(0,-1,0,-1,0,-1)),(-1,(0,-1,0,-1,0,0)),(4,(0,-1,0,0,0,-1)),(13,(0,-1,0,0,0,0)),(4,(0,-1,0,0,0,1)),(9,(0,-1,0,0,1,-1))]
def typedRow209 : LPoly := [(18,(0,-1,0,0,1,0)),(9,(0,-1,0,0,1,1)),(3,(0,-1,0,1,1,0)),(3,(0,-1,0,1,1,1)),(5,(0,-1,1,0,1,-1)),(10,(0,-1,1,0,1,0)),(5,(0,-1,1,0,1,1)),(1,(0,-1,1,1,1,0)),(1,(0,-1,1,1,1,1)),(-2,(0,0,-1,-1,-1,-1)),(-2,(0,0,-1,-1,-1,0)),(1,(0,0,-1,-1,0,-1)),(1,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,-1,-1)),(-2,(0,0,-1,0,-1,0)),(-1,(0,0,-1,0,-1,1)),(7,(0,0,-1,0,0,-1)),(20,(0,0,-1,0,0,0)),(7,(0,0,-1,0,0,1)),(1,(0,0,-1,1,0,0))]
def typedRow210 : LPoly := [(1,(0,0,-1,1,0,1)),(2,(0,0,0,-1,-1,-1)),(2,(0,0,0,-1,-1,0)),(5,(0,0,0,-1,0,-1)),(5,(0,0,0,-1,0,0)),(2,(0,0,0,0,-1,-1)),(4,(0,0,0,0,-1,0)),(2,(0,0,0,0,-1,1)),(36,(0,0,0,0,0,-1)),(96,(0,0,0,0,0,0)),(36,(0,0,0,0,0,1)),(2,(0,0,0,0,1,-1)),(4,(0,0,0,0,1,0)),(2,(0,0,0,0,1,1)),(5,(0,0,0,1,0,0)),(5,(0,0,0,1,0,1)),(2,(0,0,0,1,1,0)),(2,(0,0,0,1,1,1)),(1,(0,0,1,-1,0,-1)),(1,(0,0,1,-1,0,0))]
def typedRow211 : LPoly := [(7,(0,0,1,0,0,-1)),(20,(0,0,1,0,0,0)),(7,(0,0,1,0,0,1)),(-1,(0,0,1,0,1,-1)),(-2,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(1,(0,0,1,1,0,0)),(1,(0,0,1,1,0,1)),(-2,(0,0,1,1,1,0)),(-2,(0,0,1,1,1,1)),(1,(0,1,-1,-1,-1,-1)),(1,(0,1,-1,-1,-1,0)),(5,(0,1,-1,0,-1,-1)),(10,(0,1,-1,0,-1,0)),(5,(0,1,-1,0,-1,1)),(3,(0,1,0,-1,-1,-1)),(3,(0,1,0,-1,-1,0)),(9,(0,1,0,0,-1,-1)),(18,(0,1,0,0,-1,0)),(9,(0,1,0,0,-1,1))]
def typedRow212 : LPoly := [(4,(0,1,0,0,0,-1)),(13,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-1,(0,1,0,1,0,0)),(-1,(0,1,0,1,0,1)),(2,(0,1,1,0,0,-1)),(9,(0,1,1,0,0,0)),(2,(0,1,1,0,0,1)),(-1,(0,1,1,1,0,0)),(-1,(0,1,1,1,0,1)),(2,(1,-1,-1,-1,0,-1)),(2,(1,-1,-1,-1,0,0)),(2,(1,-1,0,-1,0,-1)),(2,(1,-1,0,-1,0,0)),(3,(1,-1,0,0,1,-1)),(6,(1,-1,0,0,1,0)),(3,(1,-1,0,0,1,1)),(1,(1,-1,1,0,1,-1)),(2,(1,-1,1,0,1,0)),(1,(1,-1,1,0,1,1))]
def typedRow213 : LPoly := [(2,(1,0,-1,-1,-1,-1)),(2,(1,0,-1,-1,-1,0)),(3,(1,0,-1,-1,0,-1)),(3,(1,0,-1,-1,0,0)),(1,(1,0,-1,0,0,-1)),(2,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(9,(1,0,0,-1,0,-1)),(9,(1,0,0,-1,0,0)),(10,(1,0,0,0,0,-1)),(23,(1,0,0,0,0,0)),(10,(1,0,0,0,0,1)),(2,(1,0,0,0,1,-1)),(4,(1,0,0,0,1,0)),(2,(1,0,0,0,1,1)),(3,(1,0,1,-1,0,-1)),(3,(1,0,1,-1,0,0)),(1,(1,0,1,0,0,-1)),(2,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1))]
def typedRow214 : LPoly := [(-1,(1,0,1,0,1,-1)),(-2,(1,0,1,0,1,0)),(-1,(1,0,1,0,1,1)),(3,(1,1,-1,-1,-1,-1)),(3,(1,1,-1,-1,-1,0)),(1,(1,1,-1,0,-1,-1)),(2,(1,1,-1,0,-1,0)),(1,(1,1,-1,0,-1,1)),(5,(1,1,0,-1,-1,-1)),(5,(1,1,0,-1,-1,0)),(3,(1,1,0,0,-1,-1)),(6,(1,1,0,0,-1,0)),(3,(1,1,0,0,-1,1)),(4,(1,1,0,0,0,-1)),(11,(1,1,0,0,0,0)),(4,(1,1,0,0,0,1)),(2,(1,1,1,0,0,-1)),(7,(1,1,1,0,0,0)),(2,(1,1,1,0,0,1))]
def SixGap22Row11 : LPoly := (((typedRow206++typedRow207)++(typedRow208++typedRow209))++((typedRow210++typedRow211)++(typedRow212++(typedRow213++typedRow214))))
def typedRow215 : Residual := [(72,(0,0,0,0,0,-1)),(18,(0,1,0,0,-1,1)),(36,(0,1,0,0,-1,0)),(18,(0,1,0,0,-1,-1)),(14,(1,0,0,-1,0,0)),(18,(1,0,0,-1,0,-1)),(6,(1,1,0,-1,-1,0)),(6,(1,1,0,-1,-1,-1)),(6,(-1,0,-1,1,0,1)),(6,(-1,0,-1,1,0,0)),(14,(0,0,-1,0,0,1)),(24,(0,0,-1,0,0,0)),(14,(0,0,-1,0,0,-1)),(6,(0,1,-1,0,-1,1)),(12,(0,1,-1,0,-1,0)),(6,(0,1,-1,0,-1,-1)),(6,(1,0,-1,-1,0,0)),(6,(1,0,-1,-1,0,-1)),(2,(1,1,-1,-1,-1,0)),(2,(1,1,-1,-1,-1,-1))]
def typedRow216 : Residual := [(8,(0,-1,0,0,0,1)),(14,(0,-1,0,0,0,0)),(8,(0,-1,0,0,0,-1)),(4,(0,0,0,0,-1,1)),(4,(0,0,0,0,-1,-1)),(4,(1,-1,0,-1,0,0)),(4,(1,-1,0,-1,0,-1)),(4,(0,-1,-1,0,0,1)),(10,(0,-1,-1,0,0,0)),(4,(0,-1,-1,0,0,-1)),(4,(1,-1,-1,-1,0,0)),(4,(1,-1,-1,-1,0,-1)),(4,(1,0,-1,-1,-1,0)),(4,(1,0,-1,-1,-1,-1)),(2,(-1,-1,1,0,1,1)),(4,(-1,-1,1,0,1,0)),(2,(-1,-1,1,0,1,-1)),(2,(-1,0,1,0,0,1)),(4,(-1,0,1,0,0,0)),(2,(-1,0,1,0,0,-1))]
def typedRow217 : Residual := [(2,(0,0,1,-1,0,0)),(2,(0,0,1,-1,0,-1)),(6,(-1,-1,0,0,1,1)),(12,(-1,-1,0,0,1,0)),(6,(-1,-1,0,0,1,-1)),(20,(-1,0,0,0,0,1)),(46,(-1,0,0,0,0,0)),(20,(-1,0,0,0,0,-1)),(6,(-1,1,0,0,-1,1)),(12,(-1,1,0,0,-1,0)),(6,(-1,1,0,0,-1,-1)),(6,(0,0,0,-1,0,0)),(2,(0,0,0,-1,0,-1)),(6,(0,1,0,-1,-1,0)),(6,(0,1,0,-1,-1,-1)),(2,(-1,0,-1,0,0,1)),(4,(-1,0,-1,0,0,0)),(2,(-1,0,-1,0,0,-1)),(2,(-1,1,-1,0,-1,1)),(4,(-1,1,-1,0,-1,0))]
def typedRow218 : Residual := [(2,(-1,1,-1,0,-1,-1)),(2,(0,0,-1,-1,0,0)),(2,(0,0,-1,-1,0,-1)),(2,(0,1,-1,-1,-1,0)),(2,(0,1,-1,-1,-1,-1)),(4,(-1,-1,0,0,0,1)),(10,(-1,-1,0,0,0,0)),(4,(-1,-1,0,0,0,-1)),(4,(-1,0,0,0,-1,1)),(4,(-1,0,0,0,-1,-1)),(4,(0,0,0,-1,-1,0)),(4,(0,0,0,-1,-1,-1)),(4,(-1,-1,-1,0,0,1)),(6,(-1,-1,-1,0,0,0)),(4,(-1,-1,-1,0,0,-1))]
def SixGap22CertRow11 : CertRow := ([(2,(0,1,-1,0,-1,1),(0,-1,0,0,0,0)),(4,(0,0,-1,0,0,0),(0,0,0,0,-1,0)),(2,(0,1,-1,0,-1,-1),(0,-1,0,0,0,0)),(2,(1,0,0,-1,0,0),(-1,-1,0,0,0,0)),(2,(0,-1,0,0,0,0),(0,0,0,-1,0,-1)),(2,(0,1,-1,0,-1,0),(-1,-1,0,0,0,1)),(4,(0,0,-1,0,0,0),(-1,0,0,0,-1,0)),(2,(0,1,-1,0,-1,0),(-1,-1,0,0,0,-1)),(2,(0,-1,-1,0,0,0),(0,0,0,-1,0,0)),(2,(0,-1,-1,0,0,0),(0,0,0,-1,0,-1)),(2,(1,1,0,-1,-1,0),(-1,-1,-1,0,0,0)),(2,(1,1,-1,-1,-1,0),(-1,-1,0,0,0,0)),(2,(1,1,0,-1,-1,-1),(-1,-1,-1,0,0,0)),(2,(1,1,-1,-1,-1,-1),(-1,-1,0,0,0,0))],((typedRow215++typedRow216)++(typedRow217++typedRow218)))
def typedRow219 : LPoly := [(2,(-1,-1,-1,0,0,-1)),(7,(-1,-1,-1,0,0,0)),(2,(-1,-1,-1,0,0,1)),(4,(-1,-1,0,0,0,-1)),(11,(-1,-1,0,0,0,0)),(4,(-1,-1,0,0,0,1)),(3,(-1,-1,0,0,1,-1)),(6,(-1,-1,0,0,1,0)),(3,(-1,-1,0,0,1,1)),(5,(-1,-1,0,1,1,0)),(5,(-1,-1,0,1,1,1)),(1,(-1,-1,1,0,1,-1)),(2,(-1,-1,1,0,1,0)),(1,(-1,-1,1,0,1,1)),(3,(-1,-1,1,1,1,0)),(3,(-1,-1,1,1,1,1)),(-1,(-1,0,-1,0,-1,-1)),(-2,(-1,0,-1,0,-1,0)),(-1,(-1,0,-1,0,-1,1)),(1,(-1,0,-1,0,0,-1))]
def typedRow220 : LPoly := [(2,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,0,1))]
def SixPartition22R11PLLLRaw : LPoly := (typedRow219++typedRow220)
def typedRow221 : LPoly := [(1,(1,0,1,0,0,-1)),(2,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(-1,(1,0,1,0,1,-1)),(-2,(1,0,1,0,1,0)),(-1,(1,0,1,0,1,1)),(3,(1,1,-1,-1,-1,-1)),(3,(1,1,-1,-1,-1,0)),(1,(1,1,-1,0,-1,-1)),(2,(1,1,-1,0,-1,0)),(1,(1,1,-1,0,-1,1)),(5,(1,1,0,-1,-1,-1)),(5,(1,1,0,-1,-1,0)),(3,(1,1,0,0,-1,-1)),(6,(1,1,0,0,-1,0)),(3,(1,1,0,0,-1,1)),(4,(1,1,0,0,0,-1)),(11,(1,1,0,0,0,0)),(4,(1,1,0,0,0,1)),(2,(1,1,1,0,0,-1))]
def typedRow222 : LPoly := [(7,(1,1,1,0,0,0)),(2,(1,1,1,0,0,1))]
def SixPartition22R11PLLLVal : LPoly := (typedRow221++typedRow222)

def typedRow223 : LPoly := [(3,(-1,0,-1,1,0,0)),(3,(-1,0,-1,1,0,1)),(2,(-1,0,0,0,-1,-1)),(4,(-1,0,0,0,-1,0)),(2,(-1,0,0,0,-1,1)),(10,(-1,0,0,0,0,-1)),(23,(-1,0,0,0,0,0)),(10,(-1,0,0,0,0,1)),(9,(-1,0,0,1,0,0)),(9,(-1,0,0,1,0,1)),(1,(-1,0,1,0,0,-1)),(2,(-1,0,1,0,0,0)),(1,(-1,0,1,0,0,1)),(3,(-1,0,1,1,0,0)),(3,(-1,0,1,1,0,1)),(2,(-1,0,1,1,1,0)),(2,(-1,0,1,1,1,1)),(1,(-1,1,-1,0,-1,-1)),(2,(-1,1,-1,0,-1,0)),(1,(-1,1,-1,0,-1,1))]
def typedRow224 : LPoly := [(3,(-1,1,0,0,-1,-1)),(6,(-1,1,0,0,-1,0))]
def SixPartition22R11PLLRRaw : LPoly := (typedRow223++typedRow224)
def typedRow225 : LPoly := [(6,(1,-1,0,0,1,0)),(3,(1,-1,0,0,1,1)),(1,(1,-1,1,0,1,-1)),(2,(1,-1,1,0,1,0)),(1,(1,-1,1,0,1,1)),(2,(1,0,-1,-1,-1,-1)),(2,(1,0,-1,-1,-1,0)),(3,(1,0,-1,-1,0,-1)),(3,(1,0,-1,-1,0,0)),(1,(1,0,-1,0,0,-1)),(2,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(9,(1,0,0,-1,0,-1)),(9,(1,0,0,-1,0,0)),(10,(1,0,0,0,0,-1)),(23,(1,0,0,0,0,0)),(10,(1,0,0,0,0,1)),(2,(1,0,0,0,1,-1)),(4,(1,0,0,0,1,0)),(2,(1,0,0,0,1,1))]
def typedRow226 : LPoly := [(3,(1,0,1,-1,0,-1)),(3,(1,0,1,-1,0,0))]
def SixPartition22R11PLLRVal : LPoly := (typedRow225++typedRow226)

def SixPartition22R11PLLRaw : LPoly := SixPartition22R11PLLLRaw++SixPartition22R11PLLRRaw
def typedRow227 : LPoly := [(6,(1,-1,0,0,1,0)),(3,(1,-1,0,0,1,1)),(1,(1,-1,1,0,1,-1)),(2,(1,-1,1,0,1,0)),(1,(1,-1,1,0,1,1)),(2,(1,0,-1,-1,-1,-1)),(2,(1,0,-1,-1,-1,0)),(3,(1,0,-1,-1,0,-1)),(3,(1,0,-1,-1,0,0)),(1,(1,0,-1,0,0,-1)),(2,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(9,(1,0,0,-1,0,-1)),(9,(1,0,0,-1,0,0)),(10,(1,0,0,0,0,-1)),(23,(1,0,0,0,0,0)),(10,(1,0,0,0,0,1)),(2,(1,0,0,0,1,-1)),(4,(1,0,0,0,1,0)),(2,(1,0,0,0,1,1))]
def typedRow228 : LPoly := [(3,(1,0,1,-1,0,-1)),(3,(1,0,1,-1,0,0)),(1,(1,0,1,0,0,-1)),(2,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(-1,(1,0,1,0,1,-1)),(-2,(1,0,1,0,1,0)),(-1,(1,0,1,0,1,1)),(3,(1,1,-1,-1,-1,-1)),(3,(1,1,-1,-1,-1,0)),(1,(1,1,-1,0,-1,-1)),(2,(1,1,-1,0,-1,0)),(1,(1,1,-1,0,-1,1)),(5,(1,1,0,-1,-1,-1)),(5,(1,1,0,-1,-1,0)),(3,(1,1,0,0,-1,-1)),(6,(1,1,0,0,-1,0)),(3,(1,1,0,0,-1,1)),(4,(1,1,0,0,0,-1)),(11,(1,1,0,0,0,0))]
def typedRow229 : LPoly := [(4,(1,1,0,0,0,1)),(2,(1,1,1,0,0,-1)),(7,(1,1,1,0,0,0)),(2,(1,1,1,0,0,1))]
def SixPartition22R11PLLVal : LPoly := (typedRow227++(typedRow228++typedRow229))

def typedRow230 : LPoly := [(3,(-1,1,0,0,-1,1)),(2,(-1,1,0,1,0,0)),(2,(-1,1,0,1,0,1)),(2,(-1,1,1,1,0,0)),(2,(-1,1,1,1,0,1)),(-1,(0,-1,-1,-1,0,-1)),(-1,(0,-1,-1,-1,0,0)),(2,(0,-1,-1,0,0,-1)),(9,(0,-1,-1,0,0,0)),(2,(0,-1,-1,0,0,1)),(-1,(0,-1,0,-1,0,-1)),(-1,(0,-1,0,-1,0,0)),(4,(0,-1,0,0,0,-1)),(13,(0,-1,0,0,0,0)),(4,(0,-1,0,0,0,1)),(9,(0,-1,0,0,1,-1)),(18,(0,-1,0,0,1,0)),(9,(0,-1,0,0,1,1)),(3,(0,-1,0,1,1,0)),(3,(0,-1,0,1,1,1))]
def typedRow231 : LPoly := [(5,(0,-1,1,0,1,-1)),(10,(0,-1,1,0,1,0))]
def SixPartition22R11PLRLRaw : LPoly := (typedRow230++typedRow231)
def typedRow232 : LPoly := [(10,(0,1,-1,0,-1,0)),(5,(0,1,-1,0,-1,1)),(3,(0,1,0,-1,-1,-1)),(3,(0,1,0,-1,-1,0)),(9,(0,1,0,0,-1,-1)),(18,(0,1,0,0,-1,0)),(9,(0,1,0,0,-1,1)),(4,(0,1,0,0,0,-1)),(13,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-1,(0,1,0,1,0,0)),(-1,(0,1,0,1,0,1)),(2,(0,1,1,0,0,-1)),(9,(0,1,1,0,0,0)),(2,(0,1,1,0,0,1)),(-1,(0,1,1,1,0,0)),(-1,(0,1,1,1,0,1)),(2,(1,-1,-1,-1,0,-1)),(2,(1,-1,-1,-1,0,0)),(2,(1,-1,0,-1,0,-1))]
def typedRow233 : LPoly := [(2,(1,-1,0,-1,0,0)),(3,(1,-1,0,0,1,-1))]
def SixPartition22R11PLRLVal : LPoly := (typedRow232++typedRow233)

def typedRow234 : LPoly := [(5,(0,-1,1,0,1,1)),(1,(0,-1,1,1,1,0)),(1,(0,-1,1,1,1,1)),(-2,(0,0,-1,-1,-1,-1)),(-2,(0,0,-1,-1,-1,0)),(1,(0,0,-1,-1,0,-1)),(1,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,-1,-1)),(-2,(0,0,-1,0,-1,0)),(-1,(0,0,-1,0,-1,1)),(7,(0,0,-1,0,0,-1)),(20,(0,0,-1,0,0,0)),(7,(0,0,-1,0,0,1)),(1,(0,0,-1,1,0,0)),(1,(0,0,-1,1,0,1)),(2,(0,0,0,-1,-1,-1)),(2,(0,0,0,-1,-1,0)),(5,(0,0,0,-1,0,-1)),(5,(0,0,0,-1,0,0)),(2,(0,0,0,0,-1,-1))]
def typedRow235 : LPoly := [(4,(0,0,0,0,-1,0)),(2,(0,0,0,0,-1,1)),(36,(0,0,0,0,0,-1))]
def SixPartition22R11PLRRRaw : LPoly := (typedRow234++typedRow235)
def typedRow236 : LPoly := [(36,(0,0,0,0,0,1)),(2,(0,0,0,0,1,-1)),(4,(0,0,0,0,1,0)),(2,(0,0,0,0,1,1)),(5,(0,0,0,1,0,0)),(5,(0,0,0,1,0,1)),(2,(0,0,0,1,1,0)),(2,(0,0,0,1,1,1)),(1,(0,0,1,-1,0,-1)),(1,(0,0,1,-1,0,0)),(7,(0,0,1,0,0,-1)),(20,(0,0,1,0,0,0)),(7,(0,0,1,0,0,1)),(-1,(0,0,1,0,1,-1)),(-2,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(1,(0,0,1,1,0,0)),(1,(0,0,1,1,0,1)),(-2,(0,0,1,1,1,0)),(-2,(0,0,1,1,1,1))]
def typedRow237 : LPoly := [(1,(0,1,-1,-1,-1,-1)),(1,(0,1,-1,-1,-1,0)),(5,(0,1,-1,0,-1,-1))]
def SixPartition22R11PLRRVal : LPoly := (typedRow236++typedRow237)

def SixPartition22R11PLRRaw : LPoly := SixPartition22R11PLRLRaw++SixPartition22R11PLRRRaw
def typedRow238 : LPoly := [(36,(0,0,0,0,0,1)),(2,(0,0,0,0,1,-1)),(4,(0,0,0,0,1,0)),(2,(0,0,0,0,1,1)),(5,(0,0,0,1,0,0)),(5,(0,0,0,1,0,1)),(2,(0,0,0,1,1,0)),(2,(0,0,0,1,1,1)),(1,(0,0,1,-1,0,-1)),(1,(0,0,1,-1,0,0)),(7,(0,0,1,0,0,-1)),(20,(0,0,1,0,0,0)),(7,(0,0,1,0,0,1)),(-1,(0,0,1,0,1,-1)),(-2,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(1,(0,0,1,1,0,0)),(1,(0,0,1,1,0,1)),(-2,(0,0,1,1,1,0)),(-2,(0,0,1,1,1,1))]
def typedRow239 : LPoly := [(1,(0,1,-1,-1,-1,-1)),(1,(0,1,-1,-1,-1,0)),(5,(0,1,-1,0,-1,-1)),(10,(0,1,-1,0,-1,0)),(5,(0,1,-1,0,-1,1)),(3,(0,1,0,-1,-1,-1)),(3,(0,1,0,-1,-1,0)),(9,(0,1,0,0,-1,-1)),(18,(0,1,0,0,-1,0)),(9,(0,1,0,0,-1,1)),(4,(0,1,0,0,0,-1)),(13,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-1,(0,1,0,1,0,0)),(-1,(0,1,0,1,0,1)),(2,(0,1,1,0,0,-1)),(9,(0,1,1,0,0,0)),(2,(0,1,1,0,0,1)),(-1,(0,1,1,1,0,0)),(-1,(0,1,1,1,0,1))]
def typedRow240 : LPoly := [(2,(1,-1,-1,-1,0,-1)),(2,(1,-1,-1,-1,0,0)),(2,(1,-1,0,-1,0,-1)),(2,(1,-1,0,-1,0,0)),(3,(1,-1,0,0,1,-1))]
def SixPartition22R11PLRVal : LPoly := (typedRow238++(typedRow239++typedRow240))

def SixPartition22R11PLRaw : LPoly := SixPartition22R11PLLRaw++SixPartition22R11PLRRaw
def typedRow241 : LPoly := [(36,(0,0,0,0,0,1)),(2,(0,0,0,0,1,-1)),(4,(0,0,0,0,1,0)),(2,(0,0,0,0,1,1)),(5,(0,0,0,1,0,0)),(5,(0,0,0,1,0,1)),(2,(0,0,0,1,1,0)),(2,(0,0,0,1,1,1)),(1,(0,0,1,-1,0,-1)),(1,(0,0,1,-1,0,0)),(7,(0,0,1,0,0,-1)),(20,(0,0,1,0,0,0)),(7,(0,0,1,0,0,1)),(-1,(0,0,1,0,1,-1)),(-2,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(1,(0,0,1,1,0,0)),(1,(0,0,1,1,0,1)),(-2,(0,0,1,1,1,0)),(-2,(0,0,1,1,1,1))]
def typedRow242 : LPoly := [(1,(0,1,-1,-1,-1,-1)),(1,(0,1,-1,-1,-1,0)),(5,(0,1,-1,0,-1,-1)),(10,(0,1,-1,0,-1,0)),(5,(0,1,-1,0,-1,1)),(3,(0,1,0,-1,-1,-1)),(3,(0,1,0,-1,-1,0)),(9,(0,1,0,0,-1,-1)),(18,(0,1,0,0,-1,0)),(9,(0,1,0,0,-1,1)),(4,(0,1,0,0,0,-1)),(13,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-1,(0,1,0,1,0,0)),(-1,(0,1,0,1,0,1)),(2,(0,1,1,0,0,-1)),(9,(0,1,1,0,0,0)),(2,(0,1,1,0,0,1)),(-1,(0,1,1,1,0,0)),(-1,(0,1,1,1,0,1))]
def typedRow243 : LPoly := [(2,(1,-1,-1,-1,0,-1)),(2,(1,-1,-1,-1,0,0)),(2,(1,-1,0,-1,0,-1)),(2,(1,-1,0,-1,0,0)),(3,(1,-1,0,0,1,-1)),(6,(1,-1,0,0,1,0)),(3,(1,-1,0,0,1,1)),(1,(1,-1,1,0,1,-1)),(2,(1,-1,1,0,1,0)),(1,(1,-1,1,0,1,1)),(2,(1,0,-1,-1,-1,-1)),(2,(1,0,-1,-1,-1,0)),(3,(1,0,-1,-1,0,-1)),(3,(1,0,-1,-1,0,0)),(1,(1,0,-1,0,0,-1)),(2,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(9,(1,0,0,-1,0,-1)),(9,(1,0,0,-1,0,0)),(10,(1,0,0,0,0,-1))]
def typedRow244 : LPoly := [(23,(1,0,0,0,0,0)),(10,(1,0,0,0,0,1)),(2,(1,0,0,0,1,-1)),(4,(1,0,0,0,1,0)),(2,(1,0,0,0,1,1)),(3,(1,0,1,-1,0,-1)),(3,(1,0,1,-1,0,0)),(1,(1,0,1,0,0,-1)),(2,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(-1,(1,0,1,0,1,-1)),(-2,(1,0,1,0,1,0)),(-1,(1,0,1,0,1,1)),(3,(1,1,-1,-1,-1,-1)),(3,(1,1,-1,-1,-1,0)),(1,(1,1,-1,0,-1,-1)),(2,(1,1,-1,0,-1,0)),(1,(1,1,-1,0,-1,1)),(5,(1,1,0,-1,-1,-1)),(5,(1,1,0,-1,-1,0))]
def typedRow245 : LPoly := [(3,(1,1,0,0,-1,-1)),(6,(1,1,0,0,-1,0)),(3,(1,1,0,0,-1,1)),(4,(1,1,0,0,0,-1)),(11,(1,1,0,0,0,0)),(4,(1,1,0,0,0,1)),(2,(1,1,1,0,0,-1)),(7,(1,1,1,0,0,0)),(2,(1,1,1,0,0,1))]
def SixPartition22R11PLVal : LPoly := ((typedRow241++typedRow242)++(typedRow243++(typedRow244++typedRow245)))

def typedRow246 : LPoly := [(96,(0,0,0,0,0,0)),(36,(0,0,0,0,0,1)),(2,(0,0,0,0,1,-1)),(4,(0,0,0,0,1,0)),(2,(0,0,0,0,1,1)),(5,(0,0,0,1,0,0)),(5,(0,0,0,1,0,1)),(2,(0,0,0,1,1,0)),(2,(0,0,0,1,1,1)),(1,(0,0,1,-1,0,-1)),(1,(0,0,1,-1,0,0)),(7,(0,0,1,0,0,-1)),(20,(0,0,1,0,0,0)),(7,(0,0,1,0,0,1)),(-1,(0,0,1,0,1,-1)),(-2,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(1,(0,0,1,1,0,0)),(1,(0,0,1,1,0,1)),(-2,(0,0,1,1,1,0))]
def typedRow247 : LPoly := [(-2,(0,0,1,1,1,1)),(1,(0,1,-1,-1,-1,-1))]
def SixPartition22R11PRLLRaw : LPoly := (typedRow246++typedRow247)
def typedRow248 : LPoly := [(36,(0,0,0,0,0,1)),(2,(0,0,0,0,1,-1)),(4,(0,0,0,0,1,0)),(2,(0,0,0,0,1,1)),(5,(0,0,0,1,0,0)),(5,(0,0,0,1,0,1)),(2,(0,0,0,1,1,0)),(2,(0,0,0,1,1,1)),(1,(0,0,1,-1,0,-1)),(1,(0,0,1,-1,0,0)),(7,(0,0,1,0,0,-1)),(20,(0,0,1,0,0,0)),(7,(0,0,1,0,0,1)),(-1,(0,0,1,0,1,-1)),(-2,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(1,(0,0,1,1,0,0)),(1,(0,0,1,1,0,1)),(-2,(0,0,1,1,1,0)),(-2,(0,0,1,1,1,1))]
def typedRow249 : LPoly := [(1,(0,1,-1,-1,-1,-1))]
def SixPartition22R11PRLLVal : LPoly := (typedRow248++typedRow249)

def typedRow250 : LPoly := [(1,(0,1,-1,-1,-1,0)),(5,(0,1,-1,0,-1,-1)),(10,(0,1,-1,0,-1,0)),(5,(0,1,-1,0,-1,1)),(3,(0,1,0,-1,-1,-1)),(3,(0,1,0,-1,-1,0)),(9,(0,1,0,0,-1,-1)),(18,(0,1,0,0,-1,0)),(9,(0,1,0,0,-1,1)),(4,(0,1,0,0,0,-1)),(13,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-1,(0,1,0,1,0,0)),(-1,(0,1,0,1,0,1)),(2,(0,1,1,0,0,-1)),(9,(0,1,1,0,0,0)),(2,(0,1,1,0,0,1)),(-1,(0,1,1,1,0,0)),(-1,(0,1,1,1,0,1)),(2,(1,-1,-1,-1,0,-1))]
def typedRow251 : LPoly := [(2,(1,-1,-1,-1,0,0)),(2,(1,-1,0,-1,0,-1)),(2,(1,-1,0,-1,0,0))]
def SixPartition22R11PRLRRaw : LPoly := (typedRow250++typedRow251)
def typedRow252 : LPoly := [(1,(0,1,-1,-1,-1,0)),(5,(0,1,-1,0,-1,-1)),(10,(0,1,-1,0,-1,0)),(5,(0,1,-1,0,-1,1)),(3,(0,1,0,-1,-1,-1)),(3,(0,1,0,-1,-1,0)),(9,(0,1,0,0,-1,-1)),(18,(0,1,0,0,-1,0)),(9,(0,1,0,0,-1,1)),(4,(0,1,0,0,0,-1)),(13,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-1,(0,1,0,1,0,0)),(-1,(0,1,0,1,0,1)),(2,(0,1,1,0,0,-1)),(9,(0,1,1,0,0,0)),(2,(0,1,1,0,0,1)),(-1,(0,1,1,1,0,0)),(-1,(0,1,1,1,0,1)),(2,(1,-1,-1,-1,0,-1))]
def typedRow253 : LPoly := [(2,(1,-1,-1,-1,0,0)),(2,(1,-1,0,-1,0,-1)),(2,(1,-1,0,-1,0,0))]
def SixPartition22R11PRLRVal : LPoly := (typedRow252++typedRow253)

def SixPartition22R11PRLRaw : LPoly := SixPartition22R11PRLLRaw++SixPartition22R11PRLRRaw
def typedRow254 : LPoly := [(36,(0,0,0,0,0,1)),(2,(0,0,0,0,1,-1)),(4,(0,0,0,0,1,0)),(2,(0,0,0,0,1,1)),(5,(0,0,0,1,0,0)),(5,(0,0,0,1,0,1)),(2,(0,0,0,1,1,0)),(2,(0,0,0,1,1,1)),(1,(0,0,1,-1,0,-1)),(1,(0,0,1,-1,0,0)),(7,(0,0,1,0,0,-1)),(20,(0,0,1,0,0,0)),(7,(0,0,1,0,0,1)),(-1,(0,0,1,0,1,-1)),(-2,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(1,(0,0,1,1,0,0)),(1,(0,0,1,1,0,1)),(-2,(0,0,1,1,1,0)),(-2,(0,0,1,1,1,1))]
def typedRow255 : LPoly := [(1,(0,1,-1,-1,-1,-1)),(1,(0,1,-1,-1,-1,0)),(5,(0,1,-1,0,-1,-1)),(10,(0,1,-1,0,-1,0)),(5,(0,1,-1,0,-1,1)),(3,(0,1,0,-1,-1,-1)),(3,(0,1,0,-1,-1,0)),(9,(0,1,0,0,-1,-1)),(18,(0,1,0,0,-1,0)),(9,(0,1,0,0,-1,1)),(4,(0,1,0,0,0,-1)),(13,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-1,(0,1,0,1,0,0)),(-1,(0,1,0,1,0,1)),(2,(0,1,1,0,0,-1)),(9,(0,1,1,0,0,0)),(2,(0,1,1,0,0,1)),(-1,(0,1,1,1,0,0)),(-1,(0,1,1,1,0,1))]
def typedRow256 : LPoly := [(2,(1,-1,-1,-1,0,-1)),(2,(1,-1,-1,-1,0,0)),(2,(1,-1,0,-1,0,-1)),(2,(1,-1,0,-1,0,0))]
def SixPartition22R11PRLVal : LPoly := (typedRow254++(typedRow255++typedRow256))

def typedRow257 : LPoly := [(3,(1,-1,0,0,1,-1)),(6,(1,-1,0,0,1,0)),(3,(1,-1,0,0,1,1)),(1,(1,-1,1,0,1,-1)),(2,(1,-1,1,0,1,0)),(1,(1,-1,1,0,1,1)),(2,(1,0,-1,-1,-1,-1)),(2,(1,0,-1,-1,-1,0)),(3,(1,0,-1,-1,0,-1)),(3,(1,0,-1,-1,0,0)),(1,(1,0,-1,0,0,-1)),(2,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(9,(1,0,0,-1,0,-1)),(9,(1,0,0,-1,0,0)),(10,(1,0,0,0,0,-1)),(23,(1,0,0,0,0,0)),(10,(1,0,0,0,0,1)),(2,(1,0,0,0,1,-1)),(4,(1,0,0,0,1,0))]
def typedRow258 : LPoly := [(2,(1,0,0,0,1,1)),(3,(1,0,1,-1,0,-1))]
def SixPartition22R11PRRLRaw : LPoly := (typedRow257++typedRow258)
def typedRow259 : LPoly := [(3,(1,-1,0,0,1,-1)),(6,(1,-1,0,0,1,0)),(3,(1,-1,0,0,1,1)),(1,(1,-1,1,0,1,-1)),(2,(1,-1,1,0,1,0)),(1,(1,-1,1,0,1,1)),(2,(1,0,-1,-1,-1,-1)),(2,(1,0,-1,-1,-1,0)),(3,(1,0,-1,-1,0,-1)),(3,(1,0,-1,-1,0,0)),(1,(1,0,-1,0,0,-1)),(2,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(9,(1,0,0,-1,0,-1)),(9,(1,0,0,-1,0,0)),(10,(1,0,0,0,0,-1)),(23,(1,0,0,0,0,0)),(10,(1,0,0,0,0,1)),(2,(1,0,0,0,1,-1)),(4,(1,0,0,0,1,0))]
def typedRow260 : LPoly := [(2,(1,0,0,0,1,1)),(3,(1,0,1,-1,0,-1))]
def SixPartition22R11PRRLVal : LPoly := (typedRow259++typedRow260)

def typedRow261 : LPoly := [(3,(1,0,1,-1,0,0)),(1,(1,0,1,0,0,-1)),(2,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(-1,(1,0,1,0,1,-1)),(-2,(1,0,1,0,1,0)),(-1,(1,0,1,0,1,1)),(3,(1,1,-1,-1,-1,-1)),(3,(1,1,-1,-1,-1,0)),(1,(1,1,-1,0,-1,-1)),(2,(1,1,-1,0,-1,0)),(1,(1,1,-1,0,-1,1)),(5,(1,1,0,-1,-1,-1)),(5,(1,1,0,-1,-1,0)),(3,(1,1,0,0,-1,-1)),(6,(1,1,0,0,-1,0)),(3,(1,1,0,0,-1,1)),(4,(1,1,0,0,0,-1)),(11,(1,1,0,0,0,0)),(4,(1,1,0,0,0,1))]
def typedRow262 : LPoly := [(2,(1,1,1,0,0,-1)),(7,(1,1,1,0,0,0)),(2,(1,1,1,0,0,1))]
def SixPartition22R11PRRRRaw : LPoly := (typedRow261++typedRow262)
def typedRow263 : LPoly := [(3,(1,0,1,-1,0,0)),(1,(1,0,1,0,0,-1)),(2,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(-1,(1,0,1,0,1,-1)),(-2,(1,0,1,0,1,0)),(-1,(1,0,1,0,1,1)),(3,(1,1,-1,-1,-1,-1)),(3,(1,1,-1,-1,-1,0)),(1,(1,1,-1,0,-1,-1)),(2,(1,1,-1,0,-1,0)),(1,(1,1,-1,0,-1,1)),(5,(1,1,0,-1,-1,-1)),(5,(1,1,0,-1,-1,0)),(3,(1,1,0,0,-1,-1)),(6,(1,1,0,0,-1,0)),(3,(1,1,0,0,-1,1)),(4,(1,1,0,0,0,-1)),(11,(1,1,0,0,0,0)),(4,(1,1,0,0,0,1))]
def typedRow264 : LPoly := [(2,(1,1,1,0,0,-1)),(7,(1,1,1,0,0,0)),(2,(1,1,1,0,0,1))]
def SixPartition22R11PRRRVal : LPoly := (typedRow263++typedRow264)

def SixPartition22R11PRRRaw : LPoly := SixPartition22R11PRRLRaw++SixPartition22R11PRRRRaw
def typedRow265 : LPoly := [(3,(1,-1,0,0,1,-1)),(6,(1,-1,0,0,1,0)),(3,(1,-1,0,0,1,1)),(1,(1,-1,1,0,1,-1)),(2,(1,-1,1,0,1,0)),(1,(1,-1,1,0,1,1)),(2,(1,0,-1,-1,-1,-1)),(2,(1,0,-1,-1,-1,0)),(3,(1,0,-1,-1,0,-1)),(3,(1,0,-1,-1,0,0)),(1,(1,0,-1,0,0,-1)),(2,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(9,(1,0,0,-1,0,-1)),(9,(1,0,0,-1,0,0)),(10,(1,0,0,0,0,-1)),(23,(1,0,0,0,0,0)),(10,(1,0,0,0,0,1)),(2,(1,0,0,0,1,-1)),(4,(1,0,0,0,1,0))]
def typedRow266 : LPoly := [(2,(1,0,0,0,1,1)),(3,(1,0,1,-1,0,-1)),(3,(1,0,1,-1,0,0)),(1,(1,0,1,0,0,-1)),(2,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(-1,(1,0,1,0,1,-1)),(-2,(1,0,1,0,1,0)),(-1,(1,0,1,0,1,1)),(3,(1,1,-1,-1,-1,-1)),(3,(1,1,-1,-1,-1,0)),(1,(1,1,-1,0,-1,-1)),(2,(1,1,-1,0,-1,0)),(1,(1,1,-1,0,-1,1)),(5,(1,1,0,-1,-1,-1)),(5,(1,1,0,-1,-1,0)),(3,(1,1,0,0,-1,-1)),(6,(1,1,0,0,-1,0)),(3,(1,1,0,0,-1,1)),(4,(1,1,0,0,0,-1))]
def typedRow267 : LPoly := [(11,(1,1,0,0,0,0)),(4,(1,1,0,0,0,1)),(2,(1,1,1,0,0,-1)),(7,(1,1,1,0,0,0)),(2,(1,1,1,0,0,1))]
def SixPartition22R11PRRVal : LPoly := (typedRow265++(typedRow266++typedRow267))

def SixPartition22R11PRRaw : LPoly := SixPartition22R11PRLRaw++SixPartition22R11PRRRaw
def typedRow268 : LPoly := [(36,(0,0,0,0,0,1)),(2,(0,0,0,0,1,-1)),(4,(0,0,0,0,1,0)),(2,(0,0,0,0,1,1)),(5,(0,0,0,1,0,0)),(5,(0,0,0,1,0,1)),(2,(0,0,0,1,1,0)),(2,(0,0,0,1,1,1)),(1,(0,0,1,-1,0,-1)),(1,(0,0,1,-1,0,0)),(7,(0,0,1,0,0,-1)),(20,(0,0,1,0,0,0)),(7,(0,0,1,0,0,1)),(-1,(0,0,1,0,1,-1)),(-2,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(1,(0,0,1,1,0,0)),(1,(0,0,1,1,0,1)),(-2,(0,0,1,1,1,0)),(-2,(0,0,1,1,1,1))]
def typedRow269 : LPoly := [(1,(0,1,-1,-1,-1,-1)),(1,(0,1,-1,-1,-1,0)),(5,(0,1,-1,0,-1,-1)),(10,(0,1,-1,0,-1,0)),(5,(0,1,-1,0,-1,1)),(3,(0,1,0,-1,-1,-1)),(3,(0,1,0,-1,-1,0)),(9,(0,1,0,0,-1,-1)),(18,(0,1,0,0,-1,0)),(9,(0,1,0,0,-1,1)),(4,(0,1,0,0,0,-1)),(13,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-1,(0,1,0,1,0,0)),(-1,(0,1,0,1,0,1)),(2,(0,1,1,0,0,-1)),(9,(0,1,1,0,0,0)),(2,(0,1,1,0,0,1)),(-1,(0,1,1,1,0,0)),(-1,(0,1,1,1,0,1))]
def typedRow270 : LPoly := [(2,(1,-1,-1,-1,0,-1)),(2,(1,-1,-1,-1,0,0)),(2,(1,-1,0,-1,0,-1)),(2,(1,-1,0,-1,0,0)),(3,(1,-1,0,0,1,-1)),(6,(1,-1,0,0,1,0)),(3,(1,-1,0,0,1,1)),(1,(1,-1,1,0,1,-1)),(2,(1,-1,1,0,1,0)),(1,(1,-1,1,0,1,1)),(2,(1,0,-1,-1,-1,-1)),(2,(1,0,-1,-1,-1,0)),(3,(1,0,-1,-1,0,-1)),(3,(1,0,-1,-1,0,0)),(1,(1,0,-1,0,0,-1)),(2,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(9,(1,0,0,-1,0,-1)),(9,(1,0,0,-1,0,0)),(10,(1,0,0,0,0,-1))]
def typedRow271 : LPoly := [(23,(1,0,0,0,0,0)),(10,(1,0,0,0,0,1)),(2,(1,0,0,0,1,-1)),(4,(1,0,0,0,1,0)),(2,(1,0,0,0,1,1)),(3,(1,0,1,-1,0,-1)),(3,(1,0,1,-1,0,0)),(1,(1,0,1,0,0,-1)),(2,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(-1,(1,0,1,0,1,-1)),(-2,(1,0,1,0,1,0)),(-1,(1,0,1,0,1,1)),(3,(1,1,-1,-1,-1,-1)),(3,(1,1,-1,-1,-1,0)),(1,(1,1,-1,0,-1,-1)),(2,(1,1,-1,0,-1,0)),(1,(1,1,-1,0,-1,1)),(5,(1,1,0,-1,-1,-1)),(5,(1,1,0,-1,-1,0))]
def typedRow272 : LPoly := [(3,(1,1,0,0,-1,-1)),(6,(1,1,0,0,-1,0)),(3,(1,1,0,0,-1,1)),(4,(1,1,0,0,0,-1)),(11,(1,1,0,0,0,0)),(4,(1,1,0,0,0,1)),(2,(1,1,1,0,0,-1)),(7,(1,1,1,0,0,0)),(2,(1,1,1,0,0,1))]
def SixPartition22R11PRVal : LPoly := ((typedRow268++typedRow269)++(typedRow270++(typedRow271++typedRow272)))

def SixPartition22R11PRaw : LPoly := SixPartition22R11PLRaw++SixPartition22R11PRRaw
def typedRow273 : LPoly := [(72,(0,0,0,0,0,1)),(4,(0,0,0,0,1,-1)),(8,(0,0,0,0,1,0)),(4,(0,0,0,0,1,1)),(10,(0,0,0,1,0,0)),(10,(0,0,0,1,0,1)),(4,(0,0,0,1,1,0)),(4,(0,0,0,1,1,1)),(2,(0,0,1,-1,0,-1)),(2,(0,0,1,-1,0,0)),(14,(0,0,1,0,0,-1)),(40,(0,0,1,0,0,0)),(14,(0,0,1,0,0,1)),(-2,(0,0,1,0,1,-1)),(-4,(0,0,1,0,1,0)),(-2,(0,0,1,0,1,1)),(2,(0,0,1,1,0,0)),(2,(0,0,1,1,0,1)),(-4,(0,0,1,1,1,0)),(-4,(0,0,1,1,1,1))]
def typedRow274 : LPoly := [(2,(0,1,-1,-1,-1,-1)),(2,(0,1,-1,-1,-1,0)),(10,(0,1,-1,0,-1,-1)),(20,(0,1,-1,0,-1,0)),(10,(0,1,-1,0,-1,1)),(6,(0,1,0,-1,-1,-1)),(6,(0,1,0,-1,-1,0)),(18,(0,1,0,0,-1,-1)),(36,(0,1,0,0,-1,0)),(18,(0,1,0,0,-1,1)),(8,(0,1,0,0,0,-1)),(26,(0,1,0,0,0,0)),(8,(0,1,0,0,0,1)),(-2,(0,1,0,1,0,0)),(-2,(0,1,0,1,0,1)),(4,(0,1,1,0,0,-1)),(18,(0,1,1,0,0,0)),(4,(0,1,1,0,0,1)),(-2,(0,1,1,1,0,0)),(-2,(0,1,1,1,0,1))]
def typedRow275 : LPoly := [(4,(1,-1,-1,-1,0,-1)),(4,(1,-1,-1,-1,0,0)),(4,(1,-1,0,-1,0,-1)),(4,(1,-1,0,-1,0,0)),(6,(1,-1,0,0,1,-1)),(12,(1,-1,0,0,1,0)),(6,(1,-1,0,0,1,1)),(2,(1,-1,1,0,1,-1)),(4,(1,-1,1,0,1,0)),(2,(1,-1,1,0,1,1)),(4,(1,0,-1,-1,-1,-1)),(4,(1,0,-1,-1,-1,0)),(6,(1,0,-1,-1,0,-1)),(6,(1,0,-1,-1,0,0)),(2,(1,0,-1,0,0,-1)),(4,(1,0,-1,0,0,0)),(2,(1,0,-1,0,0,1)),(18,(1,0,0,-1,0,-1)),(18,(1,0,0,-1,0,0)),(20,(1,0,0,0,0,-1))]
def typedRow276 : LPoly := [(46,(1,0,0,0,0,0)),(20,(1,0,0,0,0,1)),(4,(1,0,0,0,1,-1)),(8,(1,0,0,0,1,0)),(4,(1,0,0,0,1,1)),(6,(1,0,1,-1,0,-1)),(6,(1,0,1,-1,0,0)),(2,(1,0,1,0,0,-1)),(4,(1,0,1,0,0,0)),(2,(1,0,1,0,0,1)),(-2,(1,0,1,0,1,-1)),(-4,(1,0,1,0,1,0)),(-2,(1,0,1,0,1,1)),(6,(1,1,-1,-1,-1,-1)),(6,(1,1,-1,-1,-1,0)),(2,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,-1,0)),(2,(1,1,-1,0,-1,1)),(10,(1,1,0,-1,-1,-1)),(10,(1,1,0,-1,-1,0))]
def typedRow277 : LPoly := [(6,(1,1,0,0,-1,-1)),(12,(1,1,0,0,-1,0)),(6,(1,1,0,0,-1,1)),(8,(1,1,0,0,0,-1)),(22,(1,1,0,0,0,0)),(8,(1,1,0,0,0,1)),(4,(1,1,1,0,0,-1)),(14,(1,1,1,0,0,0)),(4,(1,1,1,0,0,1))]
def SixPartition22R11PVal : LPoly := ((typedRow273++typedRow274)++(typedRow275++(typedRow276++typedRow277)))

def typedRow278 : LPoly := [(4,(0,1,-1,0,-1,1)),(4,(0,-1,0,0,0,0)),(-2,(0,0,-1,0,-1,1)),(8,(0,0,-1,0,0,0)),(8,(0,0,0,0,-1,0)),(-4,(0,0,-1,0,-1,0)),(4,(0,1,-1,0,-1,-1)),(4,(0,-1,0,0,0,0)),(-2,(0,0,-1,0,-1,-1)),(4,(1,0,0,-1,0,0)),(4,(-1,-1,0,0,0,0)),(-2,(0,-1,0,-1,0,0)),(4,(0,-1,0,0,0,0)),(4,(0,0,0,-1,0,-1)),(-2,(0,-1,0,-1,0,-1)),(4,(0,1,-1,0,-1,0)),(4,(-1,-1,0,0,0,1)),(-2,(-1,0,-1,0,-1,1)),(8,(0,0,-1,0,0,0)),(8,(-1,0,0,0,-1,0))]
def typedRow279 : LPoly := [(-4,(-1,0,-1,0,-1,0)),(4,(0,1,-1,0,-1,0)),(4,(-1,-1,0,0,0,-1)),(-2,(-1,0,-1,0,-1,-1)),(4,(0,-1,-1,0,0,0)),(4,(0,0,0,-1,0,0)),(-2,(0,-1,-1,-1,0,0)),(4,(0,-1,-1,0,0,0)),(4,(0,0,0,-1,0,-1))]
def SixPartition22R11QLLRaw : LPoly := (typedRow278++typedRow279)
def typedRow280 : LPoly := [(8,(0,0,0,0,1,0)),(4,(0,0,0,1,0,0)),(8,(0,0,0,1,0,1)),(16,(0,0,1,0,0,0)),(-2,(0,0,1,0,1,-1)),(-4,(0,0,1,0,1,0)),(-2,(0,0,1,0,1,1)),(4,(0,1,-1,0,-1,-1)),(8,(0,1,-1,0,-1,0)),(4,(0,1,-1,0,-1,1)),(12,(0,1,0,0,0,0)),(-2,(0,1,0,1,0,0)),(-2,(0,1,0,1,0,1)),(8,(0,1,1,0,0,0)),(-2,(0,1,1,1,0,0)),(4,(1,0,0,-1,0,0)),(8,(1,0,0,0,1,0)),(-2,(1,0,1,0,1,-1)),(-4,(1,0,1,0,1,0)),(-2,(1,0,1,0,1,1))]
def typedRow281 : LPoly := [(4,(1,1,0,0,0,-1)),(4,(1,1,0,0,0,0)),(4,(1,1,0,0,0,1))]
def SixPartition22R11QLLVal : LPoly := (typedRow280++typedRow281)

def typedRow282 : LPoly := [(-2,(0,-1,-1,-1,0,-1)),(4,(1,1,0,-1,-1,0)),(4,(-1,-1,-1,0,0,0)),(-2,(0,0,-1,-1,-1,0)),(4,(1,1,-1,-1,-1,0)),(4,(-1,-1,0,0,0,0)),(-2,(0,0,-1,-1,-1,0)),(4,(1,1,0,-1,-1,-1)),(4,(-1,-1,-1,0,0,0)),(-2,(0,0,-1,-1,-1,-1)),(4,(1,1,-1,-1,-1,-1)),(4,(-1,-1,0,0,0,0)),(-2,(0,0,-1,-1,-1,-1)),(72,(0,0,0,0,0,-1)),(18,(0,1,0,0,-1,1)),(36,(0,1,0,0,-1,0)),(18,(0,1,0,0,-1,-1)),(14,(1,0,0,-1,0,0)),(18,(1,0,0,-1,0,-1)),(6,(1,1,0,-1,-1,0))]
def typedRow283 : LPoly := [(6,(1,1,0,-1,-1,-1)),(6,(-1,0,-1,1,0,1)),(6,(-1,0,-1,1,0,0)),(14,(0,0,-1,0,0,1)),(24,(0,0,-1,0,0,0)),(14,(0,0,-1,0,0,-1)),(6,(0,1,-1,0,-1,1)),(12,(0,1,-1,0,-1,0)),(6,(0,1,-1,0,-1,-1))]
def SixPartition22R11QLRRaw : LPoly := (typedRow282++typedRow283)
def typedRow284 : LPoly := [(72,(0,0,0,0,0,1)),(14,(0,0,1,0,0,-1)),(24,(0,0,1,0,0,0)),(14,(0,0,1,0,0,1)),(-4,(0,0,1,1,1,0)),(-4,(0,0,1,1,1,1)),(6,(0,1,-1,0,-1,-1)),(12,(0,1,-1,0,-1,0)),(6,(0,1,-1,0,-1,1)),(18,(0,1,0,0,-1,-1)),(36,(0,1,0,0,-1,0)),(18,(0,1,0,0,-1,1)),(-2,(0,1,1,1,0,1)),(18,(1,0,0,-1,0,-1)),(14,(1,0,0,-1,0,0)),(6,(1,0,1,-1,0,-1)),(6,(1,0,1,-1,0,0)),(4,(1,1,-1,-1,-1,-1)),(4,(1,1,-1,-1,-1,0)),(10,(1,1,0,-1,-1,-1))]
def typedRow285 : LPoly := [(10,(1,1,0,-1,-1,0)),(8,(1,1,0,0,0,0)),(8,(1,1,1,0,0,0))]
def SixPartition22R11QLRVal : LPoly := (typedRow284++typedRow285)

def SixPartition22R11QLRaw : LPoly := SixPartition22R11QLLRaw++SixPartition22R11QLRRaw
def typedRow286 : LPoly := [(72,(0,0,0,0,0,1)),(8,(0,0,0,0,1,0)),(4,(0,0,0,1,0,0)),(8,(0,0,0,1,0,1)),(14,(0,0,1,0,0,-1)),(40,(0,0,1,0,0,0)),(14,(0,0,1,0,0,1)),(-2,(0,0,1,0,1,-1)),(-4,(0,0,1,0,1,0)),(-2,(0,0,1,0,1,1)),(-4,(0,0,1,1,1,0)),(-4,(0,0,1,1,1,1)),(10,(0,1,-1,0,-1,-1)),(20,(0,1,-1,0,-1,0)),(10,(0,1,-1,0,-1,1)),(18,(0,1,0,0,-1,-1)),(36,(0,1,0,0,-1,0)),(18,(0,1,0,0,-1,1)),(12,(0,1,0,0,0,0)),(-2,(0,1,0,1,0,0))]
def typedRow287 : LPoly := [(-2,(0,1,0,1,0,1)),(8,(0,1,1,0,0,0)),(-2,(0,1,1,1,0,0)),(-2,(0,1,1,1,0,1)),(18,(1,0,0,-1,0,-1)),(18,(1,0,0,-1,0,0)),(8,(1,0,0,0,1,0)),(6,(1,0,1,-1,0,-1)),(6,(1,0,1,-1,0,0)),(-2,(1,0,1,0,1,-1)),(-4,(1,0,1,0,1,0)),(-2,(1,0,1,0,1,1)),(4,(1,1,-1,-1,-1,-1)),(4,(1,1,-1,-1,-1,0)),(10,(1,1,0,-1,-1,-1)),(10,(1,1,0,-1,-1,0)),(4,(1,1,0,0,0,-1)),(12,(1,1,0,0,0,0)),(4,(1,1,0,0,0,1)),(8,(1,1,1,0,0,0))]
def SixPartition22R11QLVal : LPoly := (typedRow286++typedRow287)

def typedRow288 : LPoly := [(6,(1,0,-1,-1,0,0)),(6,(1,0,-1,-1,0,-1)),(2,(1,1,-1,-1,-1,0)),(2,(1,1,-1,-1,-1,-1)),(8,(0,-1,0,0,0,1)),(14,(0,-1,0,0,0,0)),(8,(0,-1,0,0,0,-1)),(4,(0,0,0,0,-1,1)),(4,(0,0,0,0,-1,-1)),(4,(1,-1,0,-1,0,0)),(4,(1,-1,0,-1,0,-1)),(4,(0,-1,-1,0,0,1)),(10,(0,-1,-1,0,0,0)),(4,(0,-1,-1,0,0,-1)),(4,(1,-1,-1,-1,0,0)),(4,(1,-1,-1,-1,0,-1)),(4,(1,0,-1,-1,-1,0)),(4,(1,0,-1,-1,-1,-1)),(2,(-1,-1,1,0,1,1)),(4,(-1,-1,1,0,1,0))]
def typedRow289 : LPoly := [(2,(-1,-1,1,0,1,-1)),(2,(-1,0,1,0,0,1)),(4,(-1,0,1,0,0,0)),(2,(-1,0,1,0,0,-1)),(2,(0,0,1,-1,0,0)),(2,(0,0,1,-1,0,-1)),(6,(-1,-1,0,0,1,1)),(12,(-1,-1,0,0,1,0)),(6,(-1,-1,0,0,1,-1))]
def SixPartition22R11QRLRaw : LPoly := (typedRow288++typedRow289)
def typedRow290 : LPoly := [(4,(0,0,0,0,1,-1)),(4,(0,0,0,0,1,1)),(2,(0,0,1,-1,0,-1)),(2,(0,0,1,-1,0,0)),(8,(0,1,0,0,0,-1)),(14,(0,1,0,0,0,0)),(8,(0,1,0,0,0,1)),(4,(0,1,1,0,0,-1)),(10,(0,1,1,0,0,0)),(4,(0,1,1,0,0,1)),(4,(1,-1,-1,-1,0,-1)),(4,(1,-1,-1,-1,0,0)),(4,(1,-1,0,-1,0,-1)),(4,(1,-1,0,-1,0,0)),(4,(1,0,-1,-1,-1,-1)),(4,(1,0,-1,-1,-1,0)),(6,(1,0,-1,-1,0,-1)),(6,(1,0,-1,-1,0,0)),(2,(1,0,-1,0,0,-1)),(4,(1,0,-1,0,0,0))]
def typedRow291 : LPoly := [(2,(1,0,-1,0,0,1)),(2,(1,1,-1,-1,-1,-1)),(2,(1,1,-1,-1,-1,0)),(2,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,-1,0)),(2,(1,1,-1,0,-1,1)),(6,(1,1,0,0,-1,-1)),(12,(1,1,0,0,-1,0)),(6,(1,1,0,0,-1,1))]
def SixPartition22R11QRLVal : LPoly := (typedRow290++typedRow291)

def typedRow292 : LPoly := [(20,(-1,0,0,0,0,1)),(46,(-1,0,0,0,0,0)),(20,(-1,0,0,0,0,-1)),(6,(-1,1,0,0,-1,1)),(12,(-1,1,0,0,-1,0)),(6,(-1,1,0,0,-1,-1)),(6,(0,0,0,-1,0,0)),(2,(0,0,0,-1,0,-1)),(6,(0,1,0,-1,-1,0)),(6,(0,1,0,-1,-1,-1)),(2,(-1,0,-1,0,0,1)),(4,(-1,0,-1,0,0,0)),(2,(-1,0,-1,0,0,-1)),(2,(-1,1,-1,0,-1,1)),(4,(-1,1,-1,0,-1,0)),(2,(-1,1,-1,0,-1,-1)),(2,(0,0,-1,-1,0,0)),(2,(0,0,-1,-1,0,-1)),(2,(0,1,-1,-1,-1,0)),(2,(0,1,-1,-1,-1,-1))]
def typedRow293 : LPoly := [(4,(-1,-1,0,0,0,1)),(10,(-1,-1,0,0,0,0)),(4,(-1,-1,0,0,0,-1)),(4,(-1,0,0,0,-1,1)),(4,(-1,0,0,0,-1,-1)),(4,(0,0,0,-1,-1,0)),(4,(0,0,0,-1,-1,-1)),(4,(-1,-1,-1,0,0,1)),(6,(-1,-1,-1,0,0,0)),(4,(-1,-1,-1,0,0,-1))]
def SixPartition22R11QRRRaw : LPoly := (typedRow292++typedRow293)
def typedRow294 : LPoly := [(6,(0,0,0,1,0,0)),(2,(0,0,0,1,0,1)),(4,(0,0,0,1,1,0)),(4,(0,0,0,1,1,1)),(2,(0,0,1,1,0,0)),(2,(0,0,1,1,0,1)),(2,(0,1,-1,-1,-1,-1)),(2,(0,1,-1,-1,-1,0)),(6,(0,1,0,-1,-1,-1)),(6,(0,1,0,-1,-1,0)),(6,(1,-1,0,0,1,-1)),(12,(1,-1,0,0,1,0)),(6,(1,-1,0,0,1,1)),(2,(1,-1,1,0,1,-1)),(4,(1,-1,1,0,1,0)),(2,(1,-1,1,0,1,1)),(20,(1,0,0,0,0,-1)),(46,(1,0,0,0,0,0)),(20,(1,0,0,0,0,1)),(4,(1,0,0,0,1,-1))]
def typedRow295 : LPoly := [(4,(1,0,0,0,1,1)),(2,(1,0,1,0,0,-1)),(4,(1,0,1,0,0,0)),(2,(1,0,1,0,0,1)),(4,(1,1,0,0,0,-1)),(10,(1,1,0,0,0,0)),(4,(1,1,0,0,0,1)),(4,(1,1,1,0,0,-1)),(6,(1,1,1,0,0,0)),(4,(1,1,1,0,0,1))]
def SixPartition22R11QRRVal : LPoly := (typedRow294++typedRow295)

def SixPartition22R11QRRaw : LPoly := SixPartition22R11QRLRaw++SixPartition22R11QRRRaw
def typedRow296 : LPoly := [(4,(0,0,0,0,1,-1)),(4,(0,0,0,0,1,1)),(6,(0,0,0,1,0,0)),(2,(0,0,0,1,0,1)),(4,(0,0,0,1,1,0)),(4,(0,0,0,1,1,1)),(2,(0,0,1,-1,0,-1)),(2,(0,0,1,-1,0,0)),(2,(0,0,1,1,0,0)),(2,(0,0,1,1,0,1)),(2,(0,1,-1,-1,-1,-1)),(2,(0,1,-1,-1,-1,0)),(6,(0,1,0,-1,-1,-1)),(6,(0,1,0,-1,-1,0)),(8,(0,1,0,0,0,-1)),(14,(0,1,0,0,0,0)),(8,(0,1,0,0,0,1)),(4,(0,1,1,0,0,-1)),(10,(0,1,1,0,0,0)),(4,(0,1,1,0,0,1))]
def typedRow297 : LPoly := [(4,(1,-1,-1,-1,0,-1)),(4,(1,-1,-1,-1,0,0)),(4,(1,-1,0,-1,0,-1)),(4,(1,-1,0,-1,0,0)),(6,(1,-1,0,0,1,-1)),(12,(1,-1,0,0,1,0)),(6,(1,-1,0,0,1,1)),(2,(1,-1,1,0,1,-1)),(4,(1,-1,1,0,1,0)),(2,(1,-1,1,0,1,1)),(4,(1,0,-1,-1,-1,-1)),(4,(1,0,-1,-1,-1,0)),(6,(1,0,-1,-1,0,-1)),(6,(1,0,-1,-1,0,0)),(2,(1,0,-1,0,0,-1)),(4,(1,0,-1,0,0,0)),(2,(1,0,-1,0,0,1)),(20,(1,0,0,0,0,-1)),(46,(1,0,0,0,0,0)),(20,(1,0,0,0,0,1))]
def typedRow298 : LPoly := [(4,(1,0,0,0,1,-1)),(4,(1,0,0,0,1,1)),(2,(1,0,1,0,0,-1)),(4,(1,0,1,0,0,0)),(2,(1,0,1,0,0,1)),(2,(1,1,-1,-1,-1,-1)),(2,(1,1,-1,-1,-1,0)),(2,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,-1,0)),(2,(1,1,-1,0,-1,1)),(6,(1,1,0,0,-1,-1)),(12,(1,1,0,0,-1,0)),(6,(1,1,0,0,-1,1)),(4,(1,1,0,0,0,-1)),(10,(1,1,0,0,0,0)),(4,(1,1,0,0,0,1)),(4,(1,1,1,0,0,-1)),(6,(1,1,1,0,0,0)),(4,(1,1,1,0,0,1))]
def SixPartition22R11QRVal : LPoly := (typedRow296++(typedRow297++typedRow298))

def SixPartition22R11QRaw : LPoly := SixPartition22R11QLRaw++SixPartition22R11QRRaw
def typedRow299 : LPoly := [(72,(0,0,0,0,0,1)),(4,(0,0,0,0,1,-1)),(8,(0,0,0,0,1,0)),(4,(0,0,0,0,1,1)),(10,(0,0,0,1,0,0)),(10,(0,0,0,1,0,1)),(4,(0,0,0,1,1,0)),(4,(0,0,0,1,1,1)),(2,(0,0,1,-1,0,-1)),(2,(0,0,1,-1,0,0)),(14,(0,0,1,0,0,-1)),(40,(0,0,1,0,0,0)),(14,(0,0,1,0,0,1)),(-2,(0,0,1,0,1,-1)),(-4,(0,0,1,0,1,0)),(-2,(0,0,1,0,1,1)),(2,(0,0,1,1,0,0)),(2,(0,0,1,1,0,1)),(-4,(0,0,1,1,1,0)),(-4,(0,0,1,1,1,1))]
def typedRow300 : LPoly := [(2,(0,1,-1,-1,-1,-1)),(2,(0,1,-1,-1,-1,0)),(10,(0,1,-1,0,-1,-1)),(20,(0,1,-1,0,-1,0)),(10,(0,1,-1,0,-1,1)),(6,(0,1,0,-1,-1,-1)),(6,(0,1,0,-1,-1,0)),(18,(0,1,0,0,-1,-1)),(36,(0,1,0,0,-1,0)),(18,(0,1,0,0,-1,1)),(8,(0,1,0,0,0,-1)),(26,(0,1,0,0,0,0)),(8,(0,1,0,0,0,1)),(-2,(0,1,0,1,0,0)),(-2,(0,1,0,1,0,1)),(4,(0,1,1,0,0,-1)),(18,(0,1,1,0,0,0)),(4,(0,1,1,0,0,1)),(-2,(0,1,1,1,0,0)),(-2,(0,1,1,1,0,1))]
def typedRow301 : LPoly := [(4,(1,-1,-1,-1,0,-1)),(4,(1,-1,-1,-1,0,0)),(4,(1,-1,0,-1,0,-1)),(4,(1,-1,0,-1,0,0)),(6,(1,-1,0,0,1,-1)),(12,(1,-1,0,0,1,0)),(6,(1,-1,0,0,1,1)),(2,(1,-1,1,0,1,-1)),(4,(1,-1,1,0,1,0)),(2,(1,-1,1,0,1,1)),(4,(1,0,-1,-1,-1,-1)),(4,(1,0,-1,-1,-1,0)),(6,(1,0,-1,-1,0,-1)),(6,(1,0,-1,-1,0,0)),(2,(1,0,-1,0,0,-1)),(4,(1,0,-1,0,0,0)),(2,(1,0,-1,0,0,1)),(18,(1,0,0,-1,0,-1)),(18,(1,0,0,-1,0,0)),(20,(1,0,0,0,0,-1))]
def typedRow302 : LPoly := [(46,(1,0,0,0,0,0)),(20,(1,0,0,0,0,1)),(4,(1,0,0,0,1,-1)),(8,(1,0,0,0,1,0)),(4,(1,0,0,0,1,1)),(6,(1,0,1,-1,0,-1)),(6,(1,0,1,-1,0,0)),(2,(1,0,1,0,0,-1)),(4,(1,0,1,0,0,0)),(2,(1,0,1,0,0,1)),(-2,(1,0,1,0,1,-1)),(-4,(1,0,1,0,1,0)),(-2,(1,0,1,0,1,1)),(6,(1,1,-1,-1,-1,-1)),(6,(1,1,-1,-1,-1,0)),(2,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,-1,0)),(2,(1,1,-1,0,-1,1)),(10,(1,1,0,-1,-1,-1)),(10,(1,1,0,-1,-1,0))]
def typedRow303 : LPoly := [(6,(1,1,0,0,-1,-1)),(12,(1,1,0,0,-1,0)),(6,(1,1,0,0,-1,1)),(8,(1,1,0,0,0,-1)),(22,(1,1,0,0,0,0)),(8,(1,1,0,0,0,1)),(4,(1,1,1,0,0,-1)),(14,(1,1,1,0,0,0)),(4,(1,1,1,0,0,1))]
def SixPartition22R11QVal : LPoly := ((typedRow299++typedRow300)++(typedRow301++(typedRow302++typedRow303)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R11PLLLEq : normGapFuel 176 SixPartition22R11PLLLRaw = SixPartition22R11PLLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R11PLLREq : normGapFuel 176 SixPartition22R11PLLRRaw = SixPartition22R11PLLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R11PLLEq : normGapFuel 177 SixPartition22R11PLLRaw = SixPartition22R11PLLVal := by
  change addLP (normGapFuel 176 SixPartition22R11PLLLRaw) (normGapFuel 176 SixPartition22R11PLLRRaw) = SixPartition22R11PLLVal
  rw [SixPartition22R11PLLLEq,SixPartition22R11PLLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R11PLRLEq : normGapFuel 176 SixPartition22R11PLRLRaw = SixPartition22R11PLRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R11PLRREq : normGapFuel 176 SixPartition22R11PLRRRaw = SixPartition22R11PLRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R11PLREq : normGapFuel 177 SixPartition22R11PLRRaw = SixPartition22R11PLRVal := by
  change addLP (normGapFuel 176 SixPartition22R11PLRLRaw) (normGapFuel 176 SixPartition22R11PLRRRaw) = SixPartition22R11PLRVal
  rw [SixPartition22R11PLRLEq,SixPartition22R11PLRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R11PLEq : normGapFuel 178 SixPartition22R11PLRaw = SixPartition22R11PLVal := by
  change addLP (normGapFuel 177 SixPartition22R11PLLRaw) (normGapFuel 177 SixPartition22R11PLRRaw) = SixPartition22R11PLVal
  rw [SixPartition22R11PLLEq,SixPartition22R11PLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R11PRLLEq : normGapFuel 176 SixPartition22R11PRLLRaw = SixPartition22R11PRLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R11PRLREq : normGapFuel 176 SixPartition22R11PRLRRaw = SixPartition22R11PRLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R11PRLEq : normGapFuel 177 SixPartition22R11PRLRaw = SixPartition22R11PRLVal := by
  change addLP (normGapFuel 176 SixPartition22R11PRLLRaw) (normGapFuel 176 SixPartition22R11PRLRRaw) = SixPartition22R11PRLVal
  rw [SixPartition22R11PRLLEq,SixPartition22R11PRLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R11PRRLEq : normGapFuel 176 SixPartition22R11PRRLRaw = SixPartition22R11PRRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R11PRRREq : normGapFuel 176 SixPartition22R11PRRRRaw = SixPartition22R11PRRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R11PRREq : normGapFuel 177 SixPartition22R11PRRRaw = SixPartition22R11PRRVal := by
  change addLP (normGapFuel 176 SixPartition22R11PRRLRaw) (normGapFuel 176 SixPartition22R11PRRRRaw) = SixPartition22R11PRRVal
  rw [SixPartition22R11PRRLEq,SixPartition22R11PRRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R11PREq : normGapFuel 178 SixPartition22R11PRRaw = SixPartition22R11PRVal := by
  change addLP (normGapFuel 177 SixPartition22R11PRLRaw) (normGapFuel 177 SixPartition22R11PRRRaw) = SixPartition22R11PRVal
  rw [SixPartition22R11PRLEq,SixPartition22R11PRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R11PEq : normGapFuel 179 SixPartition22R11PRaw = SixPartition22R11PVal := by
  change addLP (normGapFuel 178 SixPartition22R11PLRaw) (normGapFuel 178 SixPartition22R11PRRaw) = SixPartition22R11PVal
  rw [SixPartition22R11PLEq,SixPartition22R11PREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R11QLLEq : normGapFuel 115 SixPartition22R11QLLRaw = SixPartition22R11QLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R11QLREq : normGapFuel 115 SixPartition22R11QLRRaw = SixPartition22R11QLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R11QLEq : normGapFuel 116 SixPartition22R11QLRaw = SixPartition22R11QLVal := by
  change addLP (normGapFuel 115 SixPartition22R11QLLRaw) (normGapFuel 115 SixPartition22R11QLRRaw) = SixPartition22R11QLVal
  rw [SixPartition22R11QLLEq,SixPartition22R11QLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R11QRLEq : normGapFuel 115 SixPartition22R11QRLRaw = SixPartition22R11QRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R11QRREq : normGapFuel 115 SixPartition22R11QRRRaw = SixPartition22R11QRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R11QREq : normGapFuel 116 SixPartition22R11QRRaw = SixPartition22R11QRVal := by
  change addLP (normGapFuel 115 SixPartition22R11QRLRaw) (normGapFuel 115 SixPartition22R11QRRRaw) = SixPartition22R11QRVal
  rw [SixPartition22R11QRLEq,SixPartition22R11QRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition22R11QEq : normGapFuel 117 SixPartition22R11QRaw = SixPartition22R11QVal := by
  change addLP (normGapFuel 116 SixPartition22R11QLRaw) (normGapFuel 116 SixPartition22R11QRRaw) = SixPartition22R11QVal
  rw [SixPartition22R11QLEq,SixPartition22R11QREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap22CompRow11 : normGapLP SixGap22Row11=normGapLP (compLP SixGap22CertRow11.1 SixGap22CertRow11.2) := by
  change normGapFuel 179 SixPartition22R11PRaw=normGapFuel 117 SixPartition22R11QRaw
  rw [SixPartition22R11PEq,SixPartition22R11QEq]
  rfl

def SixGap22UP : UPoly := [(0, SixGap22Row0),(1, SixGap22Row1),(2, SixGap22Row2),(3, SixGap22Row3),(4, SixGap22Row4),(5, SixGap22Row5),(6, SixGap22Row6),(7, SixGap22Row7),(8, SixGap22Row8),(9, SixGap22Row9),(10, SixGap22Row10),(11, SixGap22Row11)]
def SixGap22Cert : List CertRow := [SixGap22CertRow0, SixGap22CertRow1, SixGap22CertRow2, SixGap22CertRow3, SixGap22CertRow4, SixGap22CertRow5, SixGap22CertRow6, SixGap22CertRow7, SixGap22CertRow8, SixGap22CertRow9, SixGap22CertRow10, SixGap22CertRow11]
set_option maxRecDepth 8192 in
lemma SixGap22CompEq : normUP SixGap22UP = normCert SixGap22Cert := by
  change [normGapLP SixGap22Row0, normGapLP SixGap22Row1, normGapLP SixGap22Row2, normGapLP SixGap22Row3, normGapLP SixGap22Row4, normGapLP SixGap22Row5, normGapLP SixGap22Row6, normGapLP SixGap22Row7, normGapLP SixGap22Row8, normGapLP SixGap22Row9, normGapLP SixGap22Row10, normGapLP SixGap22Row11] =
    [normGapLP (compLP SixGap22CertRow0.1 SixGap22CertRow0.2), normGapLP (compLP SixGap22CertRow1.1 SixGap22CertRow1.2), normGapLP (compLP SixGap22CertRow2.1 SixGap22CertRow2.2), normGapLP (compLP SixGap22CertRow3.1 SixGap22CertRow3.2), normGapLP (compLP SixGap22CertRow4.1 SixGap22CertRow4.2), normGapLP (compLP SixGap22CertRow5.1 SixGap22CertRow5.2), normGapLP (compLP SixGap22CertRow6.1 SixGap22CertRow6.2), normGapLP (compLP SixGap22CertRow7.1 SixGap22CertRow7.2), normGapLP (compLP SixGap22CertRow8.1 SixGap22CertRow8.2), normGapLP (compLP SixGap22CertRow9.1 SixGap22CertRow9.2), normGapLP (compLP SixGap22CertRow10.1 SixGap22CertRow10.2), normGapLP (compLP SixGap22CertRow11.1 SixGap22CertRow11.2)]
  rw [SixGap22CompRow0, SixGap22CompRow1, SixGap22CompRow2, SixGap22CompRow3, SixGap22CompRow4, SixGap22CompRow5, SixGap22CompRow6, SixGap22CompRow7, SixGap22CompRow8, SixGap22CompRow9, SixGap22CompRow10, SixGap22CompRow11]
end Astra2.BenzenoidSix
end

section

namespace Astra2.BenzenoidSix
local instance BenzenoidSixDet22RootFactoredV1UPDec : DecidableEq UPoly := upDecEq
def SixDet22M (i k : Fin 11) : Entry :=
  match i.val, k.val with
  | 0, 0 => Entry.diag 2
  | 0, 1 => Entry.off (0, 0, 0, 0, 0, 0)
  | 0, 2 => Entry.off (0, 0, -1, 0, 0, 0)
  | 1, 0 => Entry.off (0, 0, 0, 0, 0, 0)
  | 1, 1 => Entry.diag 3
  | 1, 2 => Entry.off (0, 0, 0, 0, 0, 0)
  | 1, 4 => Entry.off (0, -1, 0, 0, 0, 0)
  | 1, 6 => Entry.off (0, 0, 0, 0, 0, 0)
  | 2, 0 => Entry.off (0, 0, 1, 0, 0, 0)
  | 2, 1 => Entry.off (0, 0, 0, 0, 0, 0)
  | 2, 2 => Entry.diag 3
  | 2, 3 => Entry.off (0, 0, 0, 0, -1, 0)
  | 2, 4 => Entry.off (0, -1, 0, 0, 0, 0)
  | 3, 2 => Entry.off (0, 0, 0, 0, 1, 0)
  | 3, 3 => Entry.diag 2
  | 3, 4 => Entry.off (0, 0, 0, 0, 0, 0)
  | 3, 9 => Entry.off (0, 0, 0, -1, 0, 0)
  | 4, 1 => Entry.off (0, 1, 0, 0, 0, 0)
  | 4, 2 => Entry.off (0, 1, 0, 0, 0, 0)
  | 4, 3 => Entry.off (0, 0, 0, 0, 0, 0)
  | 4, 4 => Entry.diag 3
  | 4, 6 => Entry.off (0, 0, 0, 0, 0, 0)
  | 4, 7 => Entry.off (-1, 0, 0, 0, 0, 0)
  | 4, 9 => Entry.off (0, 0, 0, -1, 0, 0)
  | 5, 5 => Entry.diag 2
  | 5, 6 => Entry.off (0, 0, 0, 0, 0, 0)
  | 5, 7 => Entry.off (0, 0, 0, 0, 0, 0)
  | 6, 1 => Entry.off (0, 0, 0, 0, 0, 0)
  | 6, 4 => Entry.off (0, 0, 0, 0, 0, 0)
  | 6, 5 => Entry.off (0, 0, 0, 0, 0, 0)
  | 6, 6 => Entry.diag 3
  | 6, 7 => Entry.off (-1, 0, 0, 0, 0, 0)
  | 7, 4 => Entry.off (1, 0, 0, 0, 0, 0)
  | 7, 5 => Entry.off (0, 0, 0, 0, 0, 0)
  | 7, 6 => Entry.off (1, 0, 0, 0, 0, 0)
  | 7, 7 => Entry.diag 3
  | 7, 8 => Entry.off (0, 0, 0, 0, 0, 0)
  | 7, 9 => Entry.off (0, 0, 0, 0, 0, 0)
  | 8, 7 => Entry.off (0, 0, 0, 0, 0, 0)
  | 8, 8 => Entry.diag 2
  | 8, 9 => Entry.off (0, 0, 0, 0, 0, 0)
  | 8, 10 => Entry.off (0, 0, 0, 0, 0, 0)
  | 9, 3 => Entry.off (0, 0, 0, 1, 0, 0)
  | 9, 4 => Entry.off (0, 0, 0, 1, 0, 0)
  | 9, 7 => Entry.off (0, 0, 0, 0, 0, 0)
  | 9, 8 => Entry.off (0, 0, 0, 0, 0, 0)
  | 9, 9 => Entry.diag 3
  | 9, 10 => Entry.off (0, 0, 0, 0, 0, -1)
  | 10, 8 => Entry.off (0, 0, 0, 0, 0, 0)
  | 10, 9 => Entry.off (0, 0, 0, 0, 0, 1)
  | 10, 10 => Entry.diag 2
  | _, _ => Entry.zero
def SixDet22UP : UPoly := SixGap22UP
def SixDet22S6_1_5_6_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S6_1_5_6_8_10 : detFuel 5 SixDet22M [1, 5, 6, 8, 10] 6 = SixDet22S6_1_5_6_8_10Val := by
  all_goals decide +kernel

def SixDet22S6_1_5_7_8_10Val : UPoly := [(3,[(-1,(0,0,0,0,0,0))]),(4,[(-3,(0,0,0,0,0,0))]),(5,[(-1,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S6_1_5_7_8_10 : detFuel 5 SixDet22M [1, 5, 7, 8, 10] 6 = SixDet22S6_1_5_7_8_10Val := by
  all_goals decide +kernel

def SixDet22S6_1_5_8_9_10Val : UPoly := [(2,[(1,(0,0,0,0,0,0))]),(3,[(7,(0,0,0,0,0,0))]),(4,[(13,(0,0,0,0,0,0))]),(5,[(1,(0,0,0,0,0,-1)),(5,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S6_1_5_8_9_10 : detFuel 5 SixDet22M [1, 5, 8, 9, 10] 6 = SixDet22S6_1_5_8_9_10Val := by
  all_goals decide +kernel

def SixDet22S6_1_6_7_8_10Val : UPoly := [(3,[(-1,(-1,0,0,0,0,0))]),(4,[(-3,(-1,0,0,0,0,0))]),(5,[(-1,(-1,0,0,0,0,0)),(-1,(-1,0,0,0,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S6_1_6_7_8_10 : detFuel 5 SixDet22M [1, 6, 7, 8, 10] 6 = SixDet22S6_1_6_7_8_10Val := by
  all_goals decide +kernel

def SixDet22S6_1_7_8_9_10Val : UPoly := [(1,[(1,(0,0,0,0,0,0))]),(2,[(10,(0,0,0,0,0,0))]),(3,[(32,(0,0,0,0,0,0))]),(4,[(1,(0,0,0,0,0,-1)),(37,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1))]),(5,[(2,(0,0,0,0,0,-1)),(11,(0,0,0,0,0,0)),(2,(0,0,0,0,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S6_1_7_8_9_10 : detFuel 5 SixDet22M [1, 7, 8, 9, 10] 6 = SixDet22S6_1_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet22S6_4_5_6_8_10Val : UPoly := [(2,[(1,(0,0,0,-1,0,0))]),(3,[(-1,(-1,0,0,-1,0,0)),(7,(0,0,0,-1,0,0))]),(4,[(-4,(-1,0,0,-1,0,0)),(15,(0,0,0,-1,0,0))]),(5,[(-3,(-1,0,0,-1,0,0)),(9,(0,0,0,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S6_4_5_6_8_10 : detFuel 5 SixDet22M [4, 5, 6, 8, 10] 6 = SixDet22S6_4_5_6_8_10Val := by
  all_goals decide +kernel

def SixDet22S6_4_5_7_8_10Val : UPoly := [(2,[(-1,(0,0,0,-1,0,0))]),(3,[(1,(-1,0,0,0,0,0)),(-7,(0,0,0,-1,0,0)),(-1,(0,0,0,0,0,0)),(1,(1,0,0,-1,0,0))]),(4,[(3,(-1,0,0,0,0,0)),(-14,(0,0,0,-1,0,0)),(-3,(0,0,0,0,0,0)),(4,(1,0,0,-1,0,0))]),(5,[(1,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1)),(-7,(0,0,0,-1,0,0)),(-1,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(3,(1,0,0,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S6_4_5_7_8_10 : detFuel 5 SixDet22M [4, 5, 7, 8, 10] 6 = SixDet22S6_4_5_7_8_10Val := by
  all_goals decide +kernel

def SixDet22S6_4_5_8_9_10Val : UPoly := [(2,[(-1,(-1,0,0,0,0,0)),(1,(0,0,0,0,0,0))]),(3,[(-7,(-1,0,0,0,0,0)),(1,(0,0,0,-1,0,0)),(7,(0,0,0,0,0,0))]),(4,[(-13,(-1,0,0,0,0,0)),(3,(0,0,0,-1,0,0)),(13,(0,0,0,0,0,0))]),(5,[(-1,(-1,0,0,0,0,-1)),(-5,(-1,0,0,0,0,0)),(-1,(-1,0,0,0,0,1)),(1,(0,0,0,-1,0,-1)),(1,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,-1)),(5,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S6_4_5_8_9_10 : detFuel 5 SixDet22M [4, 5, 8, 9, 10] 6 = SixDet22S6_4_5_8_9_10Val := by
  all_goals decide +kernel

def SixDet22S6_4_6_7_8_10Val : UPoly := [(1,[(-1,(0,0,0,-1,0,0))]),(2,[(1,(-1,0,0,0,0,0)),(-10,(0,0,0,-1,0,0))]),(3,[(5,(-1,0,0,0,0,0)),(-34,(0,0,0,-1,0,0))]),(4,[(7,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1)),(-45,(0,0,0,-1,0,0))]),(5,[(2,(-1,0,0,0,0,0)),(2,(-1,0,0,0,0,1)),(-18,(0,0,0,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S6_4_6_7_8_10 : detFuel 5 SixDet22M [4, 6, 7, 8, 10] 6 = SixDet22S6_4_6_7_8_10Val := by
  all_goals decide +kernel

def SixDet22S6_4_6_8_9_10Val : UPoly := [(1,[(-1,(-1,0,0,0,0,0))]),(2,[(-9,(-1,0,0,0,0,0)),(1,(0,0,0,-1,0,0))]),(3,[(-27,(-1,0,0,0,0,0)),(6,(0,0,0,-1,0,0))]),(4,[(-1,(-1,0,0,0,0,-1)),(-31,(-1,0,0,0,0,0)),(-1,(-1,0,0,0,0,1)),(1,(0,0,0,-1,0,-1)),(10,(0,0,0,-1,0,0))]),(5,[(-2,(-1,0,0,0,0,-1)),(-10,(-1,0,0,0,0,0)),(-2,(-1,0,0,0,0,1)),(3,(0,0,0,-1,0,-1)),(3,(0,0,0,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S6_4_6_8_9_10 : detFuel 5 SixDet22M [4, 6, 8, 9, 10] 6 = SixDet22S6_4_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet22S6_4_7_8_9_10Val : UPoly := [(1,[(1,(0,0,0,0,0,0))]),(2,[(9,(0,0,0,0,0,0))]),(3,[(25,(0,0,0,0,0,0)),(1,(1,0,0,-1,0,0))]),(4,[(1,(0,0,0,0,0,-1)),(24,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(3,(1,0,0,-1,0,0))]),(5,[(1,(0,0,0,0,0,-1)),(6,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(1,(1,0,0,-1,0,-1)),(1,(1,0,0,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S6_4_7_8_9_10 : detFuel 5 SixDet22M [4, 7, 8, 9, 10] 6 = SixDet22S6_4_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet22S6_5_6_8_9_10Val : UPoly := [(1,[(-1,(0,0,0,0,0,0))]),(2,[(1,(-1,0,0,0,0,0)),(-10,(0,0,0,0,0,0))]),(3,[(7,(-1,0,0,0,0,0)),(-34,(0,0,0,0,0,0))]),(4,[(13,(-1,0,0,0,0,0)),(-1,(0,0,0,0,0,-1)),(-44,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1))]),(5,[(1,(-1,0,0,0,0,-1)),(5,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1)),(-3,(0,0,0,0,0,-1)),(-15,(0,0,0,0,0,0)),(-3,(0,0,0,0,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S6_5_6_8_9_10 : detFuel 5 SixDet22M [5, 6, 8, 9, 10] 6 = SixDet22S6_5_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet22S6_5_7_8_9_10Val : UPoly := [(1,[(1,(0,0,0,0,0,0))]),(2,[(10,(0,0,0,0,0,0)),(-1,(1,0,0,0,0,0))]),(3,[(32,(0,0,0,0,0,0)),(-7,(1,0,0,0,0,0))]),(4,[(1,(0,0,0,0,0,-1)),(37,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(-13,(1,0,0,0,0,0))]),(5,[(2,(0,0,0,0,0,-1)),(11,(0,0,0,0,0,0)),(2,(0,0,0,0,0,1)),(-1,(1,0,0,0,0,-1)),(-5,(1,0,0,0,0,0)),(-1,(1,0,0,0,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S6_5_7_8_9_10 : detFuel 5 SixDet22M [5, 7, 8, 9, 10] 6 = SixDet22S6_5_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet22S6_6_7_8_9_10Val : UPoly := [(0,[(1,(0,0,0,0,0,0))]),(1,[(13,(0,0,0,0,0,0))]),(2,[(61,(0,0,0,0,0,0))]),(3,[(1,(0,0,0,0,0,-1)),(126,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1))]),(4,[(5,(0,0,0,0,0,-1)),(109,(0,0,0,0,0,0)),(5,(0,0,0,0,0,1))]),(5,[(5,(0,0,0,0,0,-1)),(28,(0,0,0,0,0,0)),(5,(0,0,0,0,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S6_6_7_8_9_10 : detFuel 5 SixDet22M [6, 7, 8, 9, 10] 6 = SixDet22S6_6_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet22S5_0_1_5_6_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S5_0_1_5_6_8_10 : detFuel 6 SixDet22M [0, 1, 5, 6, 8, 10] 5 = SixDet22S5_0_1_5_6_8_10Val := by
  all_goals decide +kernel

def SixDet22S5_0_1_5_7_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S5_0_1_5_7_8_10 : detFuel 6 SixDet22M [0, 1, 5, 7, 8, 10] 5 = SixDet22S5_0_1_5_7_8_10Val := by
  all_goals decide +kernel

def SixDet22S5_0_4_5_6_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S5_0_4_5_6_8_10 : detFuel 6 SixDet22M [0, 4, 5, 6, 8, 10] 5 = SixDet22S5_0_4_5_6_8_10Val := by
  all_goals decide +kernel

def SixDet22S5_0_4_5_7_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S5_0_4_5_7_8_10 : detFuel 6 SixDet22M [0, 4, 5, 7, 8, 10] 5 = SixDet22S5_0_4_5_7_8_10Val := by
  all_goals decide +kernel

def SixDet22S5_0_5_6_7_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S5_0_5_6_7_8_10 : detFuel 6 SixDet22M [0, 5, 6, 7, 8, 10] 5 = SixDet22S5_0_5_6_7_8_10Val := by
  all_goals decide +kernel

def SixDet22S5_0_5_6_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S5_0_5_6_8_9_10 : detFuel 6 SixDet22M [0, 5, 6, 8, 9, 10] 5 = SixDet22S5_0_5_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet22S5_0_5_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S5_0_5_7_8_9_10 : detFuel 6 SixDet22M [0, 5, 7, 8, 9, 10] 5 = SixDet22S5_0_5_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet22S5_1_2_4_5_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S5_1_2_4_5_8_10 : detFuel 6 SixDet22M [1, 2, 4, 5, 8, 10] 5 = SixDet22S5_1_2_4_5_8_10Val := by
  all_goals decide +kernel

def SixDet22S5_1_2_5_6_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S5_1_2_5_6_8_10 : detFuel 6 SixDet22M [1, 2, 5, 6, 8, 10] 5 = SixDet22S5_1_2_5_6_8_10Val := by
  all_goals decide +kernel

def SixDet22S5_1_2_5_7_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S5_1_2_5_7_8_10 : detFuel 6 SixDet22M [1, 2, 5, 7, 8, 10] 5 = SixDet22S5_1_2_5_7_8_10Val := by
  all_goals decide +kernel

def SixDet22S5_1_2_5_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S5_1_2_5_8_9_10 : detFuel 6 SixDet22M [1, 2, 5, 8, 9, 10] 5 = SixDet22S5_1_2_5_8_9_10Val := by
  all_goals decide +kernel

def SixDet22S5_1_3_4_5_8_10Val : UPoly := [(3,[(-1,(-1,0,0,-1,0,0))]),(4,[(-6,(-1,0,0,-1,0,0))]),(5,[(-11,(-1,0,0,-1,0,0))]),(6,[(-6,(-1,0,0,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S5_1_3_4_5_8_10 : detFuel 6 SixDet22M [1, 3, 4, 5, 8, 10] 5 = SixDet22S5_1_3_4_5_8_10Val := by
  all_goals decide +kernel

def SixDet22S5_1_3_5_6_8_10Val : UPoly := [(3,[(1,(-1,0,0,-1,0,0))]),(4,[(6,(-1,0,0,-1,0,0)),(-1,(0,0,0,-1,0,0))]),(5,[(11,(-1,0,0,-1,0,0)),(-4,(0,0,0,-1,0,0))]),(6,[(6,(-1,0,0,-1,0,0)),(-3,(0,0,0,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S5_1_3_5_6_8_10 : detFuel 6 SixDet22M [1, 3, 5, 6, 8, 10] 5 = SixDet22S5_1_3_5_6_8_10Val := by
  all_goals decide +kernel

def SixDet22S5_1_3_5_7_8_10Val : UPoly := [(2,[(1,(0,0,0,-1,0,0))]),(3,[(9,(0,0,0,-1,0,0))]),(4,[(27,(0,0,0,-1,0,0))]),(5,[(31,(0,0,0,-1,0,0))]),(6,[(11,(0,0,0,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S5_1_3_5_7_8_10 : detFuel 6 SixDet22M [1, 3, 5, 7, 8, 10] 5 = SixDet22S5_1_3_5_7_8_10Val := by
  all_goals decide +kernel

def SixDet22S5_1_3_5_8_9_10Val : UPoly := [(3,[(-1,(0,0,0,-1,0,0))]),(4,[(-5,(0,0,0,-1,0,0))]),(5,[(-1,(0,0,0,-1,0,-1)),(-7,(0,0,0,-1,0,0))]),(6,[(-2,(0,0,0,-1,0,-1)),(-2,(0,0,0,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S5_1_3_5_8_9_10 : detFuel 6 SixDet22M [1, 3, 5, 8, 9, 10] 5 = SixDet22S5_1_3_5_8_9_10Val := by
  all_goals decide +kernel

def SixDet22S5_1_4_5_6_8_10Val : UPoly := [(3,[(1,(-1,0,0,-1,0,0))]),(4,[(6,(-1,0,0,-1,0,0)),(-1,(0,0,0,-1,0,0))]),(5,[(11,(-1,0,0,-1,0,0)),(-4,(0,0,0,-1,0,0))]),(6,[(6,(-1,0,0,-1,0,0)),(-3,(0,0,0,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S5_1_4_5_6_8_10 : detFuel 6 SixDet22M [1, 4, 5, 6, 8, 10] 5 = SixDet22S5_1_4_5_6_8_10Val := by
  all_goals decide +kernel

def SixDet22S5_1_4_5_7_8_10Val : UPoly := [(2,[(1,(0,0,0,-1,0,0))]),(3,[(-1,(-1,0,0,0,0,0)),(9,(0,0,0,-1,0,0))]),(4,[(-5,(-1,0,0,0,0,0)),(27,(0,0,0,-1,0,0))]),(5,[(-7,(-1,0,0,0,0,0)),(-1,(-1,0,0,0,0,1)),(31,(0,0,0,-1,0,0))]),(6,[(-2,(-1,0,0,0,0,0)),(-2,(-1,0,0,0,0,1)),(11,(0,0,0,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S5_1_4_5_7_8_10 : detFuel 6 SixDet22M [1, 4, 5, 7, 8, 10] 5 = SixDet22S5_1_4_5_7_8_10Val := by
  all_goals decide +kernel

def SixDet22S5_1_4_5_8_9_10Val : UPoly := [(2,[(1,(-1,0,0,0,0,0))]),(3,[(9,(-1,0,0,0,0,0)),(-1,(0,0,0,-1,0,0))]),(4,[(27,(-1,0,0,0,0,0)),(-5,(0,0,0,-1,0,0))]),(5,[(1,(-1,0,0,0,0,-1)),(31,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1)),(-1,(0,0,0,-1,0,-1)),(-7,(0,0,0,-1,0,0))]),(6,[(2,(-1,0,0,0,0,-1)),(10,(-1,0,0,0,0,0)),(2,(-1,0,0,0,0,1)),(-2,(0,0,0,-1,0,-1)),(-2,(0,0,0,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S5_1_4_5_8_9_10 : detFuel 6 SixDet22M [1, 4, 5, 8, 9, 10] 5 = SixDet22S5_1_4_5_8_9_10Val := by
  all_goals decide +kernel

def SixDet22S5_1_5_6_7_8_10Val : UPoly := [(3,[(1,(-1,0,0,0,0,0))]),(4,[(5,(-1,0,0,0,0,0)),(-1,(0,0,0,0,0,0))]),(5,[(7,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1)),(-3,(0,0,0,0,0,0))]),(6,[(2,(-1,0,0,0,0,0)),(2,(-1,0,0,0,0,1)),(-1,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S5_1_5_6_7_8_10 : detFuel 6 SixDet22M [1, 5, 6, 7, 8, 10] 5 = SixDet22S5_1_5_6_7_8_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 2) (detFuel 5 SixDet22M [1, 6, 7, 8, 10] 6))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet22M [1, 5, 7, 8, 10] 6)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet22M [1, 5, 6, 8, 10] 6))) ([]))) = SixDet22S5_1_5_6_7_8_10Val
  rw [SixDet22S6_1_6_7_8_10, SixDet22S6_1_5_7_8_10, SixDet22S6_1_5_6_8_10]
  all_goals decide +kernel

def SixDet22S5_1_5_6_8_9_10Val : UPoly := [(2,[(-1,(-1,0,0,0,0,0))]),(3,[(-9,(-1,0,0,0,0,0)),(1,(0,0,0,0,0,0))]),(4,[(-27,(-1,0,0,0,0,0)),(7,(0,0,0,0,0,0))]),(5,[(-1,(-1,0,0,0,0,-1)),(-31,(-1,0,0,0,0,0)),(-1,(-1,0,0,0,0,1)),(13,(0,0,0,0,0,0))]),(6,[(-2,(-1,0,0,0,0,-1)),(-10,(-1,0,0,0,0,0)),(-2,(-1,0,0,0,0,1)),(1,(0,0,0,0,0,-1)),(5,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S5_1_5_6_8_9_10 : detFuel 6 SixDet22M [1, 5, 6, 8, 9, 10] 5 = SixDet22S5_1_5_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet22S5_1_5_7_8_9_10Val : UPoly := [(1,[(-1,(0,0,0,0,0,0))]),(2,[(-12,(0,0,0,0,0,0))]),(3,[(-51,(0,0,0,0,0,0))]),(4,[(-1,(0,0,0,0,0,-1)),(-94,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1))]),(5,[(-4,(0,0,0,0,0,-1)),(-72,(0,0,0,0,0,0)),(-4,(0,0,0,0,0,1))]),(6,[(-3,(0,0,0,0,0,-1)),(-17,(0,0,0,0,0,0)),(-3,(0,0,0,0,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S5_1_5_7_8_9_10 : detFuel 6 SixDet22M [1, 5, 7, 8, 9, 10] 5 = SixDet22S5_1_5_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 2) (detFuel 5 SixDet22M [1, 7, 8, 9, 10] 6))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet22M [1, 5, 8, 9, 10] 6)) ([])) = SixDet22S5_1_5_7_8_9_10Val
  rw [SixDet22S6_1_7_8_9_10, SixDet22S6_1_5_8_9_10]
  all_goals decide +kernel

def SixDet22S5_2_3_4_5_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S5_2_3_4_5_8_10 : detFuel 6 SixDet22M [2, 3, 4, 5, 8, 10] 5 = SixDet22S5_2_3_4_5_8_10Val := by
  all_goals decide +kernel

def SixDet22S5_2_3_5_6_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S5_2_3_5_6_8_10 : detFuel 6 SixDet22M [2, 3, 5, 6, 8, 10] 5 = SixDet22S5_2_3_5_6_8_10Val := by
  all_goals decide +kernel

def SixDet22S5_2_3_5_7_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S5_2_3_5_7_8_10 : detFuel 6 SixDet22M [2, 3, 5, 7, 8, 10] 5 = SixDet22S5_2_3_5_7_8_10Val := by
  all_goals decide +kernel

def SixDet22S5_2_4_5_6_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S5_2_4_5_6_8_10 : detFuel 6 SixDet22M [2, 4, 5, 6, 8, 10] 5 = SixDet22S5_2_4_5_6_8_10Val := by
  all_goals decide +kernel

def SixDet22S5_2_4_5_7_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S5_2_4_5_7_8_10 : detFuel 6 SixDet22M [2, 4, 5, 7, 8, 10] 5 = SixDet22S5_2_4_5_7_8_10Val := by
  all_goals decide +kernel

def SixDet22S5_2_4_5_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S5_2_4_5_8_9_10 : detFuel 6 SixDet22M [2, 4, 5, 8, 9, 10] 5 = SixDet22S5_2_4_5_8_9_10Val := by
  all_goals decide +kernel

def SixDet22S5_2_5_6_7_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S5_2_5_6_7_8_10 : detFuel 6 SixDet22M [2, 5, 6, 7, 8, 10] 5 = SixDet22S5_2_5_6_7_8_10Val := by
  all_goals decide +kernel

def SixDet22S5_2_5_6_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S5_2_5_6_8_9_10 : detFuel 6 SixDet22M [2, 5, 6, 8, 9, 10] 5 = SixDet22S5_2_5_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet22S5_2_5_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S5_2_5_7_8_9_10 : detFuel 6 SixDet22M [2, 5, 7, 8, 9, 10] 5 = SixDet22S5_2_5_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet22S5_3_4_5_6_8_10Val : UPoly := [(2,[(1,(-1,0,0,-1,0,0))]),(3,[(8,(-1,0,0,-1,0,0))]),(4,[(22,(-1,0,0,-1,0,0)),(1,(0,0,0,-1,0,0))]),(5,[(24,(-1,0,0,-1,0,0)),(4,(0,0,0,-1,0,0))]),(6,[(9,(-1,0,0,-1,0,0)),(3,(0,0,0,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S5_3_4_5_6_8_10 : detFuel 6 SixDet22M [3, 4, 5, 6, 8, 10] 5 = SixDet22S5_3_4_5_6_8_10Val := by
  all_goals decide +kernel

def SixDet22S5_3_4_5_7_8_10Val : UPoly := [(2,[(-1,(0,0,0,-1,0,0))]),(3,[(-8,(0,0,0,-1,0,0))]),(4,[(-1,(-1,0,0,-1,0,0)),(-21,(0,0,0,-1,0,0))]),(5,[(-4,(-1,0,0,-1,0,0)),(-20,(0,0,0,-1,0,0))]),(6,[(-3,(-1,0,0,-1,0,0)),(-5,(0,0,0,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S5_3_4_5_7_8_10 : detFuel 6 SixDet22M [3, 4, 5, 7, 8, 10] 5 = SixDet22S5_3_4_5_7_8_10Val := by
  all_goals decide +kernel

def SixDet22S5_3_4_5_8_9_10Val : UPoly := [(3,[(1,(0,0,0,-1,0,0))]),(4,[(5,(0,0,0,-1,0,0))]),(5,[(1,(0,0,0,-1,0,-1)),(7,(0,0,0,-1,0,0))]),(6,[(2,(0,0,0,-1,0,-1)),(2,(0,0,0,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S5_3_4_5_8_9_10 : detFuel 6 SixDet22M [3, 4, 5, 8, 9, 10] 5 = SixDet22S5_3_4_5_8_9_10Val := by
  all_goals decide +kernel

def SixDet22S5_3_5_6_7_8_10Val : UPoly := [(1,[(1,(0,0,0,-1,0,0))]),(2,[(12,(0,0,0,-1,0,0))]),(3,[(52,(0,0,0,-1,0,0))]),(4,[(1,(-1,0,0,-1,0,0)),(99,(0,0,0,-1,0,0)),(1,(1,0,0,-1,0,0))]),(5,[(4,(-1,0,0,-1,0,0)),(79,(0,0,0,-1,0,0)),(4,(1,0,0,-1,0,0))]),(6,[(3,(-1,0,0,-1,0,0)),(20,(0,0,0,-1,0,0)),(3,(1,0,0,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S5_3_5_6_7_8_10 : detFuel 6 SixDet22M [3, 5, 6, 7, 8, 10] 5 = SixDet22S5_3_5_6_7_8_10Val := by
  all_goals decide +kernel

def SixDet22S5_3_5_6_8_9_10Val : UPoly := [(2,[(-1,(0,0,0,-1,0,0))]),(3,[(-8,(0,0,0,-1,0,0))]),(4,[(-1,(0,0,0,-1,0,-1)),(-21,(0,0,0,-1,0,0))]),(5,[(-5,(0,0,0,-1,0,-1)),(-20,(0,0,0,-1,0,0))]),(6,[(-5,(0,0,0,-1,0,-1)),(-5,(0,0,0,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S5_3_5_6_8_9_10 : detFuel 6 SixDet22M [3, 5, 6, 8, 9, 10] 5 = SixDet22S5_3_5_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet22S5_3_5_7_8_9_10Val : UPoly := [(3,[(-1,(1,0,0,-1,0,0))]),(4,[(1,(0,0,0,-1,0,0)),(-5,(1,0,0,-1,0,0))]),(5,[(3,(0,0,0,-1,0,0)),(-1,(1,0,0,-1,0,-1)),(-7,(1,0,0,-1,0,0))]),(6,[(1,(0,0,0,-1,0,-1)),(1,(0,0,0,-1,0,0)),(-2,(1,0,0,-1,0,-1)),(-2,(1,0,0,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S5_3_5_7_8_9_10 : detFuel 6 SixDet22M [3, 5, 7, 8, 9, 10] 5 = SixDet22S5_3_5_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet22S5_4_5_6_7_8_10Val : UPoly := [(1,[(1,(0,0,0,-1,0,0))]),(2,[(-1,(-1,0,0,0,0,0)),(12,(0,0,0,-1,0,0))]),(3,[(-7,(-1,0,0,0,0,0)),(52,(0,0,0,-1,0,0))]),(4,[(1,(-1,0,0,-1,0,0)),(-16,(-1,0,0,0,0,0)),(-1,(-1,0,0,0,0,1)),(99,(0,0,0,-1,0,0)),(-1,(0,0,0,0,0,0)),(1,(1,0,0,-1,0,0))]),(5,[(4,(-1,0,0,-1,0,0)),(-13,(-1,0,0,0,0,0)),(-4,(-1,0,0,0,0,1)),(79,(0,0,0,-1,0,0)),(-3,(0,0,0,0,0,0)),(4,(1,0,0,-1,0,0))]),(6,[(3,(-1,0,0,-1,0,0)),(-3,(-1,0,0,0,0,0)),(-3,(-1,0,0,0,0,1)),(20,(0,0,0,-1,0,0)),(-1,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(3,(1,0,0,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S5_4_5_6_7_8_10 : detFuel 6 SixDet22M [4, 5, 6, 7, 8, 10] 5 = SixDet22S5_4_5_6_7_8_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 2) (detFuel 5 SixDet22M [4, 6, 7, 8, 10] 6))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet22M [4, 5, 7, 8, 10] 6)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet22M [4, 5, 6, 8, 10] 6))) ([]))) = SixDet22S5_4_5_6_7_8_10Val
  rw [SixDet22S6_4_6_7_8_10, SixDet22S6_4_5_7_8_10, SixDet22S6_4_5_6_8_10]
  all_goals decide +kernel

def SixDet22S5_4_5_6_8_9_10Val : UPoly := [(1,[(1,(-1,0,0,0,0,0))]),(2,[(11,(-1,0,0,0,0,0)),(-1,(0,0,0,-1,0,0))]),(3,[(44,(-1,0,0,0,0,0)),(-8,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,0))]),(4,[(1,(-1,0,0,0,0,-1)),(78,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1)),(-1,(0,0,0,-1,0,-1)),(-21,(0,0,0,-1,0,0)),(7,(0,0,0,0,0,0))]),(5,[(4,(-1,0,0,0,0,-1)),(59,(-1,0,0,0,0,0)),(4,(-1,0,0,0,0,1)),(-5,(0,0,0,-1,0,-1)),(-20,(0,0,0,-1,0,0)),(13,(0,0,0,0,0,0))]),(6,[(3,(-1,0,0,0,0,-1)),(15,(-1,0,0,0,0,0)),(3,(-1,0,0,0,0,1)),(-5,(0,0,0,-1,0,-1)),(-5,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,-1)),(5,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S5_4_5_6_8_9_10 : detFuel 6 SixDet22M [4, 5, 6, 8, 9, 10] 5 = SixDet22S5_4_5_6_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 2) (detFuel 5 SixDet22M [4, 6, 8, 9, 10] 6))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet22M [4, 5, 8, 9, 10] 6)) ([])) = SixDet22S5_4_5_6_8_9_10Val
  rw [SixDet22S6_4_6_8_9_10, SixDet22S6_4_5_8_9_10]
  all_goals decide +kernel

def SixDet22S5_4_5_7_8_9_10Val : UPoly := [(1,[(-1,(0,0,0,0,0,0))]),(2,[(-11,(0,0,0,0,0,0))]),(3,[(-1,(-1,0,0,0,0,0)),(-42,(0,0,0,0,0,0)),(-1,(1,0,0,-1,0,0))]),(4,[(-7,(-1,0,0,0,0,0)),(1,(0,0,0,-1,0,0)),(-1,(0,0,0,0,0,-1)),(-67,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(-5,(1,0,0,-1,0,0))]),(5,[(-13,(-1,0,0,0,0,0)),(3,(0,0,0,-1,0,0)),(-3,(0,0,0,0,0,-1)),(-41,(0,0,0,0,0,0)),(-3,(0,0,0,0,0,1)),(-1,(1,0,0,-1,0,-1)),(-7,(1,0,0,-1,0,0))]),(6,[(-1,(-1,0,0,0,0,-1)),(-5,(-1,0,0,0,0,0)),(-1,(-1,0,0,0,0,1)),(1,(0,0,0,-1,0,-1)),(1,(0,0,0,-1,0,0)),(-1,(0,0,0,0,0,-1)),(-7,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(-2,(1,0,0,-1,0,-1)),(-2,(1,0,0,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S5_4_5_7_8_9_10 : detFuel 6 SixDet22M [4, 5, 7, 8, 9, 10] 5 = SixDet22S5_4_5_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 2) (detFuel 5 SixDet22M [4, 7, 8, 9, 10] 6))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet22M [4, 5, 8, 9, 10] 6)) ([])) = SixDet22S5_4_5_7_8_9_10Val
  rw [SixDet22S6_4_7_8_9_10, SixDet22S6_4_5_8_9_10]
  all_goals decide +kernel

def SixDet22S5_5_6_7_8_9_10Val : UPoly := [(0,[(1,(0,0,0,0,0,0))]),(1,[(15,(0,0,0,0,0,0))]),(2,[(85,(0,0,0,0,0,0))]),(3,[(1,(-1,0,0,0,0,0)),(1,(0,0,0,0,0,-1)),(228,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(1,(1,0,0,0,0,0))]),(4,[(7,(-1,0,0,0,0,0)),(7,(0,0,0,0,0,-1)),(295,(0,0,0,0,0,0)),(7,(0,0,0,0,0,1)),(7,(1,0,0,0,0,0))]),(5,[(13,(-1,0,0,0,0,0)),(13,(0,0,0,0,0,-1)),(165,(0,0,0,0,0,0)),(13,(0,0,0,0,0,1)),(13,(1,0,0,0,0,0))]),(6,[(1,(-1,0,0,0,0,-1)),(5,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1)),(5,(0,0,0,0,0,-1)),(30,(0,0,0,0,0,0)),(5,(0,0,0,0,0,1)),(1,(1,0,0,0,0,-1)),(5,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S5_5_6_7_8_9_10 : detFuel 6 SixDet22M [5, 6, 7, 8, 9, 10] 5 = SixDet22S5_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.diag 2) (detFuel 5 SixDet22M [6, 7, 8, 9, 10] 6)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet22M [5, 7, 8, 9, 10] 6))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet22M [5, 6, 8, 9, 10] 6)) ([]))) = SixDet22S5_5_6_7_8_9_10Val
  rw [SixDet22S6_6_7_8_9_10, SixDet22S6_5_7_8_9_10, SixDet22S6_5_6_8_9_10]
  all_goals decide +kernel

def SixDet22S4_0_1_3_5_7_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S4_0_1_3_5_7_8_10 : detFuel 7 SixDet22M [0, 1, 3, 5, 7, 8, 10] 4 = SixDet22S4_0_1_3_5_7_8_10Val := by
  all_goals decide +kernel

def SixDet22S4_0_1_4_5_7_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S4_0_1_4_5_7_8_10 : detFuel 7 SixDet22M [0, 1, 4, 5, 7, 8, 10] 4 = SixDet22S4_0_1_4_5_7_8_10Val := by
  all_goals decide +kernel

def SixDet22S4_0_1_5_6_7_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S4_0_1_5_6_7_8_10 : detFuel 7 SixDet22M [0, 1, 5, 6, 7, 8, 10] 4 = SixDet22S4_0_1_5_6_7_8_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet22M [0, 5, 6, 7, 8, 10] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet22M [0, 1, 5, 7, 8, 10] 5))) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet22M [0, 1, 5, 6, 8, 10] 5)) ([]))) = SixDet22S4_0_1_5_6_7_8_10Val
  rw [SixDet22S5_0_5_6_7_8_10, SixDet22S5_0_1_5_7_8_10, SixDet22S5_0_1_5_6_8_10]
  all_goals decide +kernel

def SixDet22S4_0_1_5_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S4_0_1_5_7_8_9_10 : detFuel 7 SixDet22M [0, 1, 5, 7, 8, 9, 10] 4 = SixDet22S4_0_1_5_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet22S4_0_2_3_5_7_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S4_0_2_3_5_7_8_10 : detFuel 7 SixDet22M [0, 2, 3, 5, 7, 8, 10] 4 = SixDet22S4_0_2_3_5_7_8_10Val := by
  all_goals decide +kernel

def SixDet22S4_0_2_4_5_7_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S4_0_2_4_5_7_8_10 : detFuel 7 SixDet22M [0, 2, 4, 5, 7, 8, 10] 4 = SixDet22S4_0_2_4_5_7_8_10Val := by
  all_goals decide +kernel

def SixDet22S4_0_2_5_6_7_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S4_0_2_5_6_7_8_10 : detFuel 7 SixDet22M [0, 2, 5, 6, 7, 8, 10] 4 = SixDet22S4_0_2_5_6_7_8_10Val := by
  all_goals decide +kernel

def SixDet22S4_0_2_5_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S4_0_2_5_7_8_9_10 : detFuel 7 SixDet22M [0, 2, 5, 7, 8, 9, 10] 4 = SixDet22S4_0_2_5_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet22S4_0_3_4_5_7_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S4_0_3_4_5_7_8_10 : detFuel 7 SixDet22M [0, 3, 4, 5, 7, 8, 10] 4 = SixDet22S4_0_3_4_5_7_8_10Val := by
  all_goals decide +kernel

def SixDet22S4_0_3_5_6_7_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S4_0_3_5_6_7_8_10 : detFuel 7 SixDet22M [0, 3, 5, 6, 7, 8, 10] 4 = SixDet22S4_0_3_5_6_7_8_10Val := by
  all_goals decide +kernel

def SixDet22S4_0_3_5_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S4_0_3_5_7_8_9_10 : detFuel 7 SixDet22M [0, 3, 5, 7, 8, 9, 10] 4 = SixDet22S4_0_3_5_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet22S4_0_4_5_6_7_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S4_0_4_5_6_7_8_10 : detFuel 7 SixDet22M [0, 4, 5, 6, 7, 8, 10] 4 = SixDet22S4_0_4_5_6_7_8_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet22M [0, 5, 6, 7, 8, 10] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet22M [0, 4, 5, 7, 8, 10] 5))) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet22M [0, 4, 5, 6, 8, 10] 5)) ([]))) = SixDet22S4_0_4_5_6_7_8_10Val
  rw [SixDet22S5_0_5_6_7_8_10, SixDet22S5_0_4_5_7_8_10, SixDet22S5_0_4_5_6_8_10]
  all_goals decide +kernel

def SixDet22S4_0_4_5_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S4_0_4_5_7_8_9_10 : detFuel 7 SixDet22M [0, 4, 5, 7, 8, 9, 10] 4 = SixDet22S4_0_4_5_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet22S4_0_5_6_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S4_0_5_6_7_8_9_10 : detFuel 7 SixDet22M [0, 5, 6, 7, 8, 9, 10] 4 = SixDet22S4_0_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet22M [0, 5, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet22M [0, 5, 6, 8, 9, 10] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet22M [0, 5, 6, 7, 8, 10] 5))) ([]))) = SixDet22S4_0_5_6_7_8_9_10Val
  rw [SixDet22S5_0_5_7_8_9_10, SixDet22S5_0_5_6_8_9_10, SixDet22S5_0_5_6_7_8_10]
  all_goals decide +kernel

def SixDet22S4_1_2_3_5_7_8_10Val : UPoly := [(3,[(-1,(0,-1,0,-1,0,0))]),(4,[(-9,(0,-1,0,-1,0,0))]),(5,[(-27,(0,-1,0,-1,0,0))]),(6,[(-31,(0,-1,0,-1,0,0))]),(7,[(-11,(0,-1,0,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S4_1_2_3_5_7_8_10 : detFuel 7 SixDet22M [1, 2, 3, 5, 7, 8, 10] 4 = SixDet22S4_1_2_3_5_7_8_10Val := by
  all_goals decide +kernel

def SixDet22S4_1_2_4_5_7_8_10Val : UPoly := [(3,[(-1,(0,-1,0,-1,0,0))]),(4,[(1,(-1,-1,0,0,0,0)),(-9,(0,-1,0,-1,0,0))]),(5,[(5,(-1,-1,0,0,0,0)),(-27,(0,-1,0,-1,0,0))]),(6,[(7,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,0,1)),(-31,(0,-1,0,-1,0,0))]),(7,[(2,(-1,-1,0,0,0,0)),(2,(-1,-1,0,0,0,1)),(-11,(0,-1,0,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S4_1_2_4_5_7_8_10 : detFuel 7 SixDet22M [1, 2, 4, 5, 7, 8, 10] 4 = SixDet22S4_1_2_4_5_7_8_10Val := by
  change addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet22M [2, 4, 5, 7, 8, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet22M [1, 4, 5, 7, 8, 10] 5))) (addUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet22M [1, 2, 5, 7, 8, 10] 5)) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet22M [1, 2, 4, 5, 8, 10] 5)) ([])))) = SixDet22S4_1_2_4_5_7_8_10Val
  rw [SixDet22S5_2_4_5_7_8_10, SixDet22S5_1_4_5_7_8_10, SixDet22S5_1_2_5_7_8_10, SixDet22S5_1_2_4_5_8_10]
  all_goals decide +kernel

def SixDet22S4_1_2_5_6_7_8_10Val : UPoly := [(4,[(-1,(-1,-1,0,0,0,0))]),(5,[(-5,(-1,-1,0,0,0,0)),(1,(0,-1,0,0,0,0))]),(6,[(-7,(-1,-1,0,0,0,0)),(-1,(-1,-1,0,0,0,1)),(3,(0,-1,0,0,0,0))]),(7,[(-2,(-1,-1,0,0,0,0)),(-2,(-1,-1,0,0,0,1)),(1,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S4_1_2_5_6_7_8_10 : detFuel 7 SixDet22M [1, 2, 5, 6, 7, 8, 10] 4 = SixDet22S4_1_2_5_6_7_8_10Val := by
  change addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet22M [2, 5, 6, 7, 8, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet22M [1, 5, 6, 7, 8, 10] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet22M [1, 2, 5, 7, 8, 10] 5))) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet22M [1, 2, 5, 6, 8, 10] 5)) ([])))) = SixDet22S4_1_2_5_6_7_8_10Val
  rw [SixDet22S5_2_5_6_7_8_10, SixDet22S5_1_5_6_7_8_10, SixDet22S5_1_2_5_7_8_10, SixDet22S5_1_2_5_6_8_10]
  all_goals decide +kernel

def SixDet22S4_1_2_5_7_8_9_10Val : UPoly := [(2,[(1,(0,-1,0,0,0,0))]),(3,[(12,(0,-1,0,0,0,0))]),(4,[(51,(0,-1,0,0,0,0))]),(5,[(1,(0,-1,0,0,0,-1)),(94,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1))]),(6,[(4,(0,-1,0,0,0,-1)),(72,(0,-1,0,0,0,0)),(4,(0,-1,0,0,0,1))]),(7,[(3,(0,-1,0,0,0,-1)),(17,(0,-1,0,0,0,0)),(3,(0,-1,0,0,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S4_1_2_5_7_8_9_10 : detFuel 7 SixDet22M [1, 2, 5, 7, 8, 9, 10] 4 = SixDet22S4_1_2_5_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet22M [2, 5, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet22M [1, 5, 7, 8, 9, 10] 5))) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet22M [1, 2, 5, 8, 9, 10] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet22M [1, 2, 5, 7, 8, 10] 5))) ([])))) = SixDet22S4_1_2_5_7_8_9_10Val
  rw [SixDet22S5_2_5_7_8_9_10, SixDet22S5_1_5_7_8_9_10, SixDet22S5_1_2_5_8_9_10, SixDet22S5_1_2_5_7_8_10]
  all_goals decide +kernel

def SixDet22S4_1_3_4_5_7_8_10Val : UPoly := [(2,[(1,(0,0,0,-1,0,0))]),(3,[(-1,(0,-1,0,-1,0,0)),(11,(0,0,0,-1,0,0))]),(4,[(1,(-1,0,0,0,0,0)),(-8,(0,-1,0,-1,0,0)),(44,(0,0,0,-1,0,0))]),(5,[(-1,(-1,-1,0,-1,0,0)),(5,(-1,0,0,0,0,0)),(-21,(0,-1,0,-1,0,0)),(79,(0,0,0,-1,0,0))]),(6,[(-4,(-1,-1,0,-1,0,0)),(7,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1)),(-20,(0,-1,0,-1,0,0)),(62,(0,0,0,-1,0,0))]),(7,[(-3,(-1,-1,0,-1,0,0)),(2,(-1,0,0,0,0,0)),(2,(-1,0,0,0,0,1)),(-5,(0,-1,0,-1,0,0)),(16,(0,0,0,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S4_1_3_4_5_7_8_10 : detFuel 7 SixDet22M [1, 3, 4, 5, 7, 8, 10] 4 = SixDet22S4_1_3_4_5_7_8_10Val := by
  change addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet22M [3, 4, 5, 7, 8, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet22M [1, 4, 5, 7, 8, 10] 5))) (addUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet22M [1, 3, 5, 7, 8, 10] 5)) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet22M [1, 3, 4, 5, 8, 10] 5)) ([])))) = SixDet22S4_1_3_4_5_7_8_10Val
  rw [SixDet22S5_3_4_5_7_8_10, SixDet22S5_1_4_5_7_8_10, SixDet22S5_1_3_5_7_8_10, SixDet22S5_1_3_4_5_8_10]
  all_goals decide +kernel

def SixDet22S4_1_3_5_6_7_8_10Val : UPoly := [(2,[(1,(0,-1,0,-1,0,0))]),(3,[(12,(0,-1,0,-1,0,0)),(-1,(0,0,0,-1,0,0))]),(4,[(-1,(-1,0,0,0,0,0)),(52,(0,-1,0,-1,0,0)),(-8,(0,0,0,-1,0,0))]),(5,[(1,(-1,-1,0,-1,0,0)),(-5,(-1,0,0,0,0,0)),(99,(0,-1,0,-1,0,0)),(-21,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,0)),(1,(1,-1,0,-1,0,0)),(-1,(1,0,0,-1,0,0))]),(6,[(4,(-1,-1,0,-1,0,0)),(-7,(-1,0,0,0,0,0)),(-1,(-1,0,0,0,0,1)),(79,(0,-1,0,-1,0,0)),(-20,(0,0,0,-1,0,0)),(3,(0,0,0,0,0,0)),(4,(1,-1,0,-1,0,0)),(-4,(1,0,0,-1,0,0))]),(7,[(3,(-1,-1,0,-1,0,0)),(-2,(-1,0,0,0,0,0)),(-2,(-1,0,0,0,0,1)),(20,(0,-1,0,-1,0,0)),(-5,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(3,(1,-1,0,-1,0,0)),(-3,(1,0,0,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S4_1_3_5_6_7_8_10 : detFuel 7 SixDet22M [1, 3, 5, 6, 7, 8, 10] 4 = SixDet22S4_1_3_5_6_7_8_10Val := by
  change addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet22M [3, 5, 6, 7, 8, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet22M [1, 5, 6, 7, 8, 10] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet22M [1, 3, 5, 7, 8, 10] 5))) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet22M [1, 3, 5, 6, 8, 10] 5)) ([])))) = SixDet22S4_1_3_5_6_7_8_10Val
  rw [SixDet22S5_3_5_6_7_8_10, SixDet22S5_1_5_6_7_8_10, SixDet22S5_1_3_5_7_8_10, SixDet22S5_1_3_5_6_8_10]
  all_goals decide +kernel

def SixDet22S4_1_3_5_7_8_9_10Val : UPoly := [(2,[(1,(0,0,0,0,0,0))]),(3,[(11,(0,0,0,0,0,0))]),(4,[(42,(0,0,0,0,0,0)),(-1,(1,-1,0,-1,0,0)),(1,(1,0,0,-1,0,0))]),(5,[(1,(0,-1,0,-1,0,0)),(1,(0,0,0,0,0,-1)),(67,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(-5,(1,-1,0,-1,0,0)),(5,(1,0,0,-1,0,0))]),(6,[(3,(0,-1,0,-1,0,0)),(4,(0,0,0,0,0,-1)),(41,(0,0,0,0,0,0)),(4,(0,0,0,0,0,1)),(-1,(1,-1,0,-1,0,-1)),(-7,(1,-1,0,-1,0,0)),(1,(1,0,0,-1,0,-1)),(7,(1,0,0,-1,0,0))]),(7,[(1,(0,-1,0,-1,0,-1)),(1,(0,-1,0,-1,0,0)),(3,(0,0,0,0,0,-1)),(6,(0,0,0,0,0,0)),(3,(0,0,0,0,0,1)),(-2,(1,-1,0,-1,0,-1)),(-2,(1,-1,0,-1,0,0)),(2,(1,0,0,-1,0,-1)),(2,(1,0,0,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S4_1_3_5_7_8_9_10 : detFuel 7 SixDet22M [1, 3, 5, 7, 8, 9, 10] 4 = SixDet22S4_1_3_5_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet22M [3, 5, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet22M [1, 5, 7, 8, 9, 10] 5))) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet22M [1, 3, 5, 8, 9, 10] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet22M [1, 3, 5, 7, 8, 10] 5))) ([])))) = SixDet22S4_1_3_5_7_8_9_10Val
  rw [SixDet22S5_3_5_7_8_9_10, SixDet22S5_1_5_7_8_9_10, SixDet22S5_1_3_5_8_9_10, SixDet22S5_1_3_5_7_8_10]
  all_goals decide +kernel

def typedRow304 : LPoly := [(1,(0,-1,0,-1,0,0))]
def typedRow305 : LPoly := [(-1,(-1,-1,0,0,0,0)),(-1,(-1,0,0,0,0,0)),(12,(0,-1,0,-1,0,0)),(-1,(0,0,0,-1,0,0))]
def typedRow306 : LPoly := [(-7,(-1,-1,0,0,0,0)),(-7,(-1,0,0,0,0,0)),(52,(0,-1,0,-1,0,0)),(-8,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,0))]
def typedRow307 : LPoly := [(1,(-1,-1,0,-1,0,0)),(-16,(-1,-1,0,0,0,0)),(-1,(-1,-1,0,0,0,1)),(-17,(-1,0,0,0,0,0)),(-1,(-1,0,0,0,0,1)),(99,(0,-1,0,-1,0,0)),(-1,(0,-1,0,0,0,0)),(-21,(0,0,0,-1,0,0)),(6,(0,0,0,0,0,0)),(1,(1,-1,0,-1,0,0)),(-1,(1,0,0,-1,0,0))]
def typedRow308 : LPoly := [(4,(-1,-1,0,-1,0,0)),(-13,(-1,-1,0,0,0,0)),(-4,(-1,-1,0,0,0,1)),(-16,(-1,0,0,0,0,0)),(-4,(-1,0,0,0,0,1)),(79,(0,-1,0,-1,0,0)),(-3,(0,-1,0,0,0,0)),(-20,(0,0,0,-1,0,0)),(10,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(4,(1,-1,0,-1,0,0)),(-4,(1,0,0,-1,0,0))]
def typedRow309 : LPoly := [(3,(-1,-1,0,-1,0,0)),(-3,(-1,-1,0,0,0,0)),(-3,(-1,-1,0,0,0,1)),(-4,(-1,0,0,0,0,0)),(-4,(-1,0,0,0,0,1)),(20,(0,-1,0,-1,0,0)),(-1,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,0,1)),(-5,(0,0,0,-1,0,0)),(3,(0,0,0,0,0,0)),(3,(0,0,0,0,0,1)),(3,(1,-1,0,-1,0,0)),(-3,(1,0,0,-1,0,0))]
def SixDet22S4_1_4_5_6_7_8_10Val : UPoly := [(2,typedRow304),(3,typedRow305),(4,typedRow306),(5,typedRow307),(6,typedRow308),(7,typedRow309)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S4_1_4_5_6_7_8_10 : detFuel 7 SixDet22M [1, 4, 5, 6, 7, 8, 10] 4 = SixDet22S4_1_4_5_6_7_8_10Val := by
  change addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet22M [4, 5, 6, 7, 8, 10] 5)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet22M [1, 5, 6, 7, 8, 10] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet22M [1, 4, 5, 7, 8, 10] 5))) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet22M [1, 4, 5, 6, 8, 10] 5)) ([])))) = SixDet22S4_1_4_5_6_7_8_10Val
  rw [SixDet22S5_4_5_6_7_8_10, SixDet22S5_1_5_6_7_8_10, SixDet22S5_1_4_5_7_8_10, SixDet22S5_1_4_5_6_8_10]
  all_goals decide +kernel

def typedRow310 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow311 : LPoly := [(-1,(0,-1,0,0,0,0)),(15,(0,0,0,0,0,0))]
def typedRow312 : LPoly := [(-11,(0,-1,0,0,0,0)),(85,(0,0,0,0,0,0))]
def typedRow313 : LPoly := [(-1,(-1,-1,0,0,0,0)),(1,(-1,0,0,1,0,0)),(-42,(0,-1,0,0,0,0)),(1,(0,0,0,0,0,-1)),(229,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(-1,(1,-1,0,-1,0,0)),(1,(1,0,0,-1,0,0))]
def typedRow314 : LPoly := [(-7,(-1,-1,0,0,0,0)),(5,(-1,0,0,1,0,0)),(1,(0,-1,0,-1,0,0)),(-1,(0,-1,0,0,0,-1)),(-67,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,0,1)),(7,(0,0,0,0,0,-1)),(300,(0,0,0,0,0,0)),(7,(0,0,0,0,0,1)),(-5,(1,-1,0,-1,0,0)),(5,(1,0,0,-1,0,0))]
def typedRow315 : LPoly := [(-13,(-1,-1,0,0,0,0)),(7,(-1,0,0,1,0,0)),(1,(-1,0,0,1,0,1)),(3,(0,-1,0,-1,0,0)),(-3,(0,-1,0,0,0,-1)),(-41,(0,-1,0,0,0,0)),(-3,(0,-1,0,0,0,1)),(14,(0,0,0,0,0,-1)),(171,(0,0,0,0,0,0)),(14,(0,0,0,0,0,1)),(-1,(1,-1,0,-1,0,-1)),(-7,(1,-1,0,-1,0,0)),(1,(1,0,0,-1,0,-1)),(7,(1,0,0,-1,0,0))]
def typedRow316 : LPoly := [(-1,(-1,-1,0,0,0,-1)),(-5,(-1,-1,0,0,0,0)),(-1,(-1,-1,0,0,0,1)),(2,(-1,0,0,1,0,0)),(2,(-1,0,0,1,0,1)),(1,(0,-1,0,-1,0,-1)),(1,(0,-1,0,-1,0,0)),(-1,(0,-1,0,0,0,-1)),(-7,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,0,1)),(7,(0,0,0,0,0,-1)),(30,(0,0,0,0,0,0)),(7,(0,0,0,0,0,1)),(-2,(1,-1,0,-1,0,-1)),(-2,(1,-1,0,-1,0,0)),(2,(1,0,0,-1,0,-1)),(2,(1,0,0,-1,0,0))]
def SixDet22S4_1_4_5_7_8_9_10Val : UPoly := [(1,typedRow310),(2,typedRow311),(3,typedRow312),(4,typedRow313),(5,typedRow314),(6,typedRow315),(7,typedRow316)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S4_1_4_5_7_8_9_10 : detFuel 7 SixDet22M [1, 4, 5, 7, 8, 9, 10] 4 = SixDet22S4_1_4_5_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet22M [4, 5, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet22M [1, 5, 7, 8, 9, 10] 5))) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet22M [1, 4, 5, 8, 9, 10] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet22M [1, 4, 5, 7, 8, 10] 5))) ([])))) = SixDet22S4_1_4_5_7_8_9_10Val
  rw [SixDet22S5_4_5_7_8_9_10, SixDet22S5_1_5_7_8_9_10, SixDet22S5_1_4_5_8_9_10, SixDet22S5_1_4_5_7_8_10]
  all_goals decide +kernel

def typedRow317 : LPoly := [(1,(0,-1,0,0,0,0))]
def typedRow318 : LPoly := [(15,(0,-1,0,0,0,0)),(-1,(0,0,0,0,0,0))]
def typedRow319 : LPoly := [(85,(0,-1,0,0,0,0)),(-11,(0,0,0,0,0,0))]
def typedRow320 : LPoly := [(1,(-1,-1,0,0,0,0)),(-1,(-1,0,0,1,0,0)),(1,(0,-1,0,0,0,-1)),(228,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(-42,(0,0,0,0,0,0)),(1,(1,-1,0,0,0,0)),(-1,(1,0,0,0,0,0))]
def typedRow321 : LPoly := [(7,(-1,-1,0,0,0,0)),(-5,(-1,0,0,1,0,0)),(7,(0,-1,0,0,0,-1)),(295,(0,-1,0,0,0,0)),(7,(0,-1,0,0,0,1)),(-1,(0,0,0,0,0,-1)),(-67,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(1,(0,0,0,1,0,0)),(7,(1,-1,0,0,0,0)),(-7,(1,0,0,0,0,0))]
def typedRow322 : LPoly := [(13,(-1,-1,0,0,0,0)),(-7,(-1,0,0,1,0,0)),(-1,(-1,0,0,1,0,1)),(13,(0,-1,0,0,0,-1)),(165,(0,-1,0,0,0,0)),(13,(0,-1,0,0,0,1)),(-3,(0,0,0,0,0,-1)),(-41,(0,0,0,0,0,0)),(-3,(0,0,0,0,0,1)),(3,(0,0,0,1,0,0)),(13,(1,-1,0,0,0,0)),(-13,(1,0,0,0,0,0))]
def typedRow323 : LPoly := [(1,(-1,-1,0,0,0,-1)),(5,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,0,1)),(-2,(-1,0,0,1,0,0)),(-2,(-1,0,0,1,0,1)),(5,(0,-1,0,0,0,-1)),(30,(0,-1,0,0,0,0)),(5,(0,-1,0,0,0,1)),(-1,(0,0,0,0,0,-1)),(-7,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(1,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(1,(1,-1,0,0,0,-1)),(5,(1,-1,0,0,0,0)),(1,(1,-1,0,0,0,1)),(-1,(1,0,0,0,0,-1)),(-5,(1,0,0,0,0,0)),(-1,(1,0,0,0,0,1))]
def SixDet22S4_1_5_6_7_8_9_10Val : UPoly := [(1,typedRow317),(2,typedRow318),(3,typedRow319),(4,typedRow320),(5,typedRow321),(6,typedRow322),(7,typedRow323)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S4_1_5_6_7_8_9_10 : detFuel 7 SixDet22M [1, 5, 6, 7, 8, 9, 10] 4 = SixDet22S4_1_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet22M [5, 6, 7, 8, 9, 10] 5)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet22M [1, 5, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet22M [1, 5, 6, 8, 9, 10] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet22M [1, 5, 6, 7, 8, 10] 5))) ([])))) = SixDet22S4_1_5_6_7_8_9_10Val
  rw [SixDet22S5_5_6_7_8_9_10, SixDet22S5_1_5_7_8_9_10, SixDet22S5_1_5_6_8_9_10, SixDet22S5_1_5_6_7_8_10]
  all_goals decide +kernel

def SixDet22S4_2_3_4_5_7_8_10Val : UPoly := [(3,[(-1,(0,-1,0,-1,0,0))]),(4,[(-8,(0,-1,0,-1,0,0))]),(5,[(-1,(-1,-1,0,-1,0,0)),(-21,(0,-1,0,-1,0,0))]),(6,[(-4,(-1,-1,0,-1,0,0)),(-20,(0,-1,0,-1,0,0))]),(7,[(-3,(-1,-1,0,-1,0,0)),(-5,(0,-1,0,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S4_2_3_4_5_7_8_10 : detFuel 7 SixDet22M [2, 3, 4, 5, 7, 8, 10] 4 = SixDet22S4_2_3_4_5_7_8_10Val := by
  change addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet22M [3, 4, 5, 7, 8, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet22M [2, 4, 5, 7, 8, 10] 5))) (addUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet22M [2, 3, 5, 7, 8, 10] 5)) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet22M [2, 3, 4, 5, 8, 10] 5)) ([])))) = SixDet22S4_2_3_4_5_7_8_10Val
  rw [SixDet22S5_3_4_5_7_8_10, SixDet22S5_2_4_5_7_8_10, SixDet22S5_2_3_5_7_8_10, SixDet22S5_2_3_4_5_8_10]
  all_goals decide +kernel

def SixDet22S4_2_3_5_6_7_8_10Val : UPoly := [(2,[(1,(0,-1,0,-1,0,0))]),(3,[(12,(0,-1,0,-1,0,0))]),(4,[(52,(0,-1,0,-1,0,0))]),(5,[(1,(-1,-1,0,-1,0,0)),(99,(0,-1,0,-1,0,0)),(1,(1,-1,0,-1,0,0))]),(6,[(4,(-1,-1,0,-1,0,0)),(79,(0,-1,0,-1,0,0)),(4,(1,-1,0,-1,0,0))]),(7,[(3,(-1,-1,0,-1,0,0)),(20,(0,-1,0,-1,0,0)),(3,(1,-1,0,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S4_2_3_5_6_7_8_10 : detFuel 7 SixDet22M [2, 3, 5, 6, 7, 8, 10] 4 = SixDet22S4_2_3_5_6_7_8_10Val := by
  change addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet22M [3, 5, 6, 7, 8, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet22M [2, 5, 6, 7, 8, 10] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet22M [2, 3, 5, 7, 8, 10] 5))) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet22M [2, 3, 5, 6, 8, 10] 5)) ([])))) = SixDet22S4_2_3_5_6_7_8_10Val
  rw [SixDet22S5_3_5_6_7_8_10, SixDet22S5_2_5_6_7_8_10, SixDet22S5_2_3_5_7_8_10, SixDet22S5_2_3_5_6_8_10]
  all_goals decide +kernel

def SixDet22S4_2_3_5_7_8_9_10Val : UPoly := [(4,[(-1,(1,-1,0,-1,0,0))]),(5,[(1,(0,-1,0,-1,0,0)),(-5,(1,-1,0,-1,0,0))]),(6,[(3,(0,-1,0,-1,0,0)),(-1,(1,-1,0,-1,0,-1)),(-7,(1,-1,0,-1,0,0))]),(7,[(1,(0,-1,0,-1,0,-1)),(1,(0,-1,0,-1,0,0)),(-2,(1,-1,0,-1,0,-1)),(-2,(1,-1,0,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S4_2_3_5_7_8_9_10 : detFuel 7 SixDet22M [2, 3, 5, 7, 8, 9, 10] 4 = SixDet22S4_2_3_5_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet22S4_2_4_5_6_7_8_10Val : UPoly := [(2,[(1,(0,-1,0,-1,0,0))]),(3,[(-1,(-1,-1,0,0,0,0)),(12,(0,-1,0,-1,0,0))]),(4,[(-7,(-1,-1,0,0,0,0)),(52,(0,-1,0,-1,0,0))]),(5,[(1,(-1,-1,0,-1,0,0)),(-16,(-1,-1,0,0,0,0)),(-1,(-1,-1,0,0,0,1)),(99,(0,-1,0,-1,0,0)),(-1,(0,-1,0,0,0,0)),(1,(1,-1,0,-1,0,0))]),(6,[(4,(-1,-1,0,-1,0,0)),(-13,(-1,-1,0,0,0,0)),(-4,(-1,-1,0,0,0,1)),(79,(0,-1,0,-1,0,0)),(-3,(0,-1,0,0,0,0)),(4,(1,-1,0,-1,0,0))]),(7,[(3,(-1,-1,0,-1,0,0)),(-3,(-1,-1,0,0,0,0)),(-3,(-1,-1,0,0,0,1)),(20,(0,-1,0,-1,0,0)),(-1,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,0,1)),(3,(1,-1,0,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S4_2_4_5_6_7_8_10 : detFuel 7 SixDet22M [2, 4, 5, 6, 7, 8, 10] 4 = SixDet22S4_2_4_5_6_7_8_10Val := by
  change addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet22M [4, 5, 6, 7, 8, 10] 5)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet22M [2, 5, 6, 7, 8, 10] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet22M [2, 4, 5, 7, 8, 10] 5))) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet22M [2, 4, 5, 6, 8, 10] 5)) ([])))) = SixDet22S4_2_4_5_6_7_8_10Val
  rw [SixDet22S5_4_5_6_7_8_10, SixDet22S5_2_5_6_7_8_10, SixDet22S5_2_4_5_7_8_10, SixDet22S5_2_4_5_6_8_10]
  all_goals decide +kernel

def SixDet22S4_2_4_5_7_8_9_10Val : UPoly := [(2,[(-1,(0,-1,0,0,0,0))]),(3,[(-11,(0,-1,0,0,0,0))]),(4,[(-1,(-1,-1,0,0,0,0)),(-42,(0,-1,0,0,0,0)),(-1,(1,-1,0,-1,0,0))]),(5,[(-7,(-1,-1,0,0,0,0)),(1,(0,-1,0,-1,0,0)),(-1,(0,-1,0,0,0,-1)),(-67,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,0,1)),(-5,(1,-1,0,-1,0,0))]),(6,[(-13,(-1,-1,0,0,0,0)),(3,(0,-1,0,-1,0,0)),(-3,(0,-1,0,0,0,-1)),(-41,(0,-1,0,0,0,0)),(-3,(0,-1,0,0,0,1)),(-1,(1,-1,0,-1,0,-1)),(-7,(1,-1,0,-1,0,0))]),(7,[(-1,(-1,-1,0,0,0,-1)),(-5,(-1,-1,0,0,0,0)),(-1,(-1,-1,0,0,0,1)),(1,(0,-1,0,-1,0,-1)),(1,(0,-1,0,-1,0,0)),(-1,(0,-1,0,0,0,-1)),(-7,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,0,1)),(-2,(1,-1,0,-1,0,-1)),(-2,(1,-1,0,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S4_2_4_5_7_8_9_10 : detFuel 7 SixDet22M [2, 4, 5, 7, 8, 9, 10] 4 = SixDet22S4_2_4_5_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet22M [4, 5, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet22M [2, 5, 7, 8, 9, 10] 5))) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet22M [2, 4, 5, 8, 9, 10] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet22M [2, 4, 5, 7, 8, 10] 5))) ([])))) = SixDet22S4_2_4_5_7_8_9_10Val
  rw [SixDet22S5_4_5_7_8_9_10, SixDet22S5_2_5_7_8_9_10, SixDet22S5_2_4_5_8_9_10, SixDet22S5_2_4_5_7_8_10]
  all_goals decide +kernel

def SixDet22S4_2_5_6_7_8_9_10Val : UPoly := [(1,[(1,(0,-1,0,0,0,0))]),(2,[(15,(0,-1,0,0,0,0))]),(3,[(85,(0,-1,0,0,0,0))]),(4,[(1,(-1,-1,0,0,0,0)),(1,(0,-1,0,0,0,-1)),(228,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(1,(1,-1,0,0,0,0))]),(5,[(7,(-1,-1,0,0,0,0)),(7,(0,-1,0,0,0,-1)),(295,(0,-1,0,0,0,0)),(7,(0,-1,0,0,0,1)),(7,(1,-1,0,0,0,0))]),(6,[(13,(-1,-1,0,0,0,0)),(13,(0,-1,0,0,0,-1)),(165,(0,-1,0,0,0,0)),(13,(0,-1,0,0,0,1)),(13,(1,-1,0,0,0,0))]),(7,[(1,(-1,-1,0,0,0,-1)),(5,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,0,1)),(5,(0,-1,0,0,0,-1)),(30,(0,-1,0,0,0,0)),(5,(0,-1,0,0,0,1)),(1,(1,-1,0,0,0,-1)),(5,(1,-1,0,0,0,0)),(1,(1,-1,0,0,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S4_2_5_6_7_8_9_10 : detFuel 7 SixDet22M [2, 5, 6, 7, 8, 9, 10] 4 = SixDet22S4_2_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet22M [5, 6, 7, 8, 9, 10] 5)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet22M [2, 5, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet22M [2, 5, 6, 8, 9, 10] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet22M [2, 5, 6, 7, 8, 10] 5))) ([])))) = SixDet22S4_2_5_6_7_8_9_10Val
  rw [SixDet22S5_5_6_7_8_9_10, SixDet22S5_2_5_7_8_9_10, SixDet22S5_2_5_6_8_9_10, SixDet22S5_2_5_6_7_8_10]
  all_goals decide +kernel

def SixDet22S4_3_4_5_6_7_8_10Val : UPoly := [(1,[(-1,(0,0,0,-1,0,0))]),(2,[(-14,(0,0,0,-1,0,0))]),(3,[(-1,(-1,0,0,0,0,0)),(-74,(0,0,0,-1,0,0))]),(4,[(-1,(-1,0,0,-1,0,0)),(-7,(-1,0,0,0,0,0)),(-187,(0,0,0,-1,0,0)),(-1,(1,0,0,-1,0,0))]),(5,[(-5,(-1,0,0,-1,0,0)),(-16,(-1,0,0,0,0,0)),(-1,(-1,0,0,0,0,1)),(-234,(0,0,0,-1,0,0)),(-1,(0,0,0,0,0,0)),(-5,(1,0,0,-1,0,0))]),(6,[(-7,(-1,0,0,-1,0,0)),(-13,(-1,0,0,0,0,0)),(-4,(-1,0,0,0,0,1)),(-134,(0,0,0,-1,0,0)),(-3,(0,0,0,0,0,0)),(-7,(1,0,0,-1,0,0))]),(7,[(-3,(-1,0,0,-1,0,0)),(-3,(-1,0,0,0,0,0)),(-3,(-1,0,0,0,0,1)),(-26,(0,0,0,-1,0,0)),(-1,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(-3,(1,0,0,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S4_3_4_5_6_7_8_10 : detFuel 7 SixDet22M [3, 4, 5, 6, 7, 8, 10] 4 = SixDet22S4_3_4_5_6_7_8_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet22M [4, 5, 6, 7, 8, 10] 5)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet22M [3, 5, 6, 7, 8, 10] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet22M [3, 4, 5, 7, 8, 10] 5))) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet22M [3, 4, 5, 6, 8, 10] 5)) ([])))) = SixDet22S4_3_4_5_6_7_8_10Val
  rw [SixDet22S5_4_5_6_7_8_10, SixDet22S5_3_5_6_7_8_10, SixDet22S5_3_4_5_7_8_10, SixDet22S5_3_4_5_6_8_10]
  all_goals decide +kernel

def SixDet22S4_3_4_5_7_8_9_10Val : UPoly := [(2,[(-1,(0,0,0,0,0,0))]),(3,[(-10,(0,0,0,0,0,0)),(1,(1,0,0,-1,0,0))]),(4,[(-1,(-1,0,0,0,0,0)),(-1,(0,0,0,-1,0,0)),(-34,(0,0,0,0,0,0)),(6,(1,0,0,-1,0,0))]),(5,[(-6,(-1,0,0,0,0,0)),(-5,(0,0,0,-1,0,0)),(-1,(0,0,0,0,0,-1)),(-46,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(1,(1,0,0,-1,0,-1)),(12,(1,0,0,-1,0,0))]),(6,[(-9,(-1,0,0,0,0,0)),(-1,(0,0,0,-1,0,-1)),(-7,(0,0,0,-1,0,0)),(-3,(0,0,0,0,0,-1)),(-21,(0,0,0,0,0,0)),(-3,(0,0,0,0,0,1)),(3,(1,0,0,-1,0,-1)),(9,(1,0,0,-1,0,0))]),(7,[(-1,(-1,0,0,0,0,-1)),(-2,(-1,0,0,0,0,0)),(-1,(-1,0,0,0,0,1)),(-2,(0,0,0,-1,0,-1)),(-2,(0,0,0,-1,0,0)),(-1,(0,0,0,0,0,-1)),(-2,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(2,(1,0,0,-1,0,-1)),(2,(1,0,0,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S4_3_4_5_7_8_9_10 : detFuel 7 SixDet22M [3, 4, 5, 7, 8, 9, 10] 4 = SixDet22S4_3_4_5_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet22M [4, 5, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet22M [3, 5, 7, 8, 9, 10] 5))) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet22M [3, 4, 5, 8, 9, 10] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet22M [3, 4, 5, 7, 8, 10] 5))) ([])))) = SixDet22S4_3_4_5_7_8_9_10Val
  rw [SixDet22S5_4_5_7_8_9_10, SixDet22S5_3_5_7_8_9_10, SixDet22S5_3_4_5_8_9_10, SixDet22S5_3_4_5_7_8_10]
  all_goals decide +kernel

def typedRow324 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow325 : LPoly := [(14,(0,0,0,0,0,0))]
def typedRow326 : LPoly := [(73,(0,0,0,0,0,0)),(1,(1,0,0,-1,0,0))]
def typedRow327 : LPoly := [(1,(-1,0,0,0,0,0)),(1,(0,0,0,0,0,-1)),(176,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(7,(1,0,0,-1,0,0)),(1,(1,0,0,0,0,0))]
def typedRow328 : LPoly := [(6,(-1,0,0,0,0,0)),(1,(0,0,0,-1,0,0)),(7,(0,0,0,0,0,-1)),(196,(0,0,0,0,0,0)),(7,(0,0,0,0,0,1)),(1,(1,0,0,-1,0,-1)),(16,(1,0,0,-1,0,0)),(6,(1,0,0,0,0,0))]
def typedRow329 : LPoly := [(9,(-1,0,0,0,0,0)),(3,(0,0,0,-1,0,0)),(13,(0,0,0,0,0,-1)),(86,(0,0,0,0,0,0)),(13,(0,0,0,0,0,1)),(4,(1,0,0,-1,0,-1)),(13,(1,0,0,-1,0,0)),(9,(1,0,0,0,0,0))]
def typedRow330 : LPoly := [(1,(-1,0,0,0,0,-1)),(2,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1)),(1,(0,0,0,-1,0,-1)),(1,(0,0,0,-1,0,0)),(5,(0,0,0,0,0,-1)),(10,(0,0,0,0,0,0)),(5,(0,0,0,0,0,1)),(3,(1,0,0,-1,0,-1)),(3,(1,0,0,-1,0,0)),(1,(1,0,0,0,0,-1)),(2,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1))]
def SixDet22S4_3_5_6_7_8_9_10Val : UPoly := [(1,typedRow324),(2,typedRow325),(3,typedRow326),(4,typedRow327),(5,typedRow328),(6,typedRow329),(7,typedRow330)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S4_3_5_6_7_8_9_10 : detFuel 7 SixDet22M [3, 5, 6, 7, 8, 9, 10] 4 = SixDet22S4_3_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet22M [5, 6, 7, 8, 9, 10] 5)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet22M [3, 5, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet22M [3, 5, 6, 8, 9, 10] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet22M [3, 5, 6, 7, 8, 10] 5))) ([])))) = SixDet22S4_3_5_6_7_8_9_10Val
  rw [SixDet22S5_5_6_7_8_9_10, SixDet22S5_3_5_7_8_9_10, SixDet22S5_3_5_6_8_9_10, SixDet22S5_3_5_6_7_8_10]
  all_goals decide +kernel

def typedRow331 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow332 : LPoly := [(18,(0,0,0,0,0,0))]
def typedRow333 : LPoly := [(127,(0,0,0,0,0,0))]
def typedRow334 : LPoly := [(1,(-1,0,0,0,0,0)),(1,(-1,0,0,1,0,0)),(1,(0,0,0,0,0,-1)),(449,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(1,(1,0,0,-1,0,0)),(1,(1,0,0,0,0,0))]
def typedRow335 : LPoly := [(9,(-1,0,0,0,0,0)),(7,(-1,0,0,1,0,0)),(10,(0,0,0,0,0,-1)),(841,(0,0,0,0,0,0)),(10,(0,0,0,0,0,1)),(7,(1,0,0,-1,0,0)),(9,(1,0,0,0,0,0))]
def typedRow336 : LPoly := [(26,(-1,0,0,0,0,0)),(16,(-1,0,0,1,0,0)),(1,(-1,0,0,1,0,1)),(1,(0,0,0,-1,0,0)),(32,(0,0,0,0,0,-1)),(806,(0,0,0,0,0,0)),(32,(0,0,0,0,0,1)),(1,(0,0,0,1,0,0)),(1,(1,0,0,-1,0,-1)),(16,(1,0,0,-1,0,0)),(26,(1,0,0,0,0,0))]
def typedRow337 : LPoly := [(1,(-1,0,0,0,0,-1)),(27,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1)),(13,(-1,0,0,1,0,0)),(4,(-1,0,0,1,0,1)),(3,(0,0,0,-1,0,0)),(37,(0,0,0,0,0,-1)),(346,(0,0,0,0,0,0)),(37,(0,0,0,0,0,1)),(3,(0,0,0,1,0,0)),(4,(1,0,0,-1,0,-1)),(13,(1,0,0,-1,0,0)),(1,(1,0,0,0,0,-1)),(27,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1))]
def typedRow338 : LPoly := [(2,(-1,0,0,0,0,-1)),(7,(-1,0,0,0,0,0)),(2,(-1,0,0,0,0,1)),(3,(-1,0,0,1,0,0)),(3,(-1,0,0,1,0,1)),(1,(0,0,0,-1,0,-1)),(1,(0,0,0,-1,0,0)),(11,(0,0,0,0,0,-1)),(48,(0,0,0,0,0,0)),(11,(0,0,0,0,0,1)),(1,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(3,(1,0,0,-1,0,-1)),(3,(1,0,0,-1,0,0)),(2,(1,0,0,0,0,-1)),(7,(1,0,0,0,0,0)),(2,(1,0,0,0,0,1))]
def SixDet22S4_4_5_6_7_8_9_10Val : UPoly := [(0,typedRow331),(1,typedRow332),(2,typedRow333),(3,typedRow334),(4,typedRow335),(5,typedRow336),(6,typedRow337),(7,typedRow338)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S4_4_5_6_7_8_9_10 : detFuel 7 SixDet22M [4, 5, 6, 7, 8, 9, 10] 4 = SixDet22S4_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet22M [5, 6, 7, 8, 9, 10] 5)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet22M [4, 5, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet22M [4, 5, 6, 8, 9, 10] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet22M [4, 5, 6, 7, 8, 10] 5))) ([])))) = SixDet22S4_4_5_6_7_8_9_10Val
  rw [SixDet22S5_5_6_7_8_9_10, SixDet22S5_4_5_7_8_9_10, SixDet22S5_4_5_6_8_9_10, SixDet22S5_4_5_6_7_8_10]
  all_goals decide +kernel

def SixDet22S3_0_1_3_5_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S3_0_1_3_5_7_8_9_10 : detFuel 8 SixDet22M [0, 1, 3, 5, 7, 8, 9, 10] 3 = SixDet22S3_0_1_3_5_7_8_9_10Val := by
  change addUP (mulEntry (Entry.diag 2) (detFuel 7 SixDet22M [0, 1, 5, 7, 8, 9, 10] 4)) (addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 7 SixDet22M [0, 1, 3, 5, 7, 8, 10] 4)) ([])) = SixDet22S3_0_1_3_5_7_8_9_10Val
  rw [SixDet22S4_0_1_5_7_8_9_10, SixDet22S4_0_1_3_5_7_8_10]
  all_goals decide +kernel

def SixDet22S3_0_1_4_5_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S3_0_1_4_5_7_8_9_10 : detFuel 8 SixDet22M [0, 1, 4, 5, 7, 8, 9, 10] 3 = SixDet22S3_0_1_4_5_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet22M [0, 1, 5, 7, 8, 9, 10] 4)) (addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 7 SixDet22M [0, 1, 4, 5, 7, 8, 10] 4)) ([])) = SixDet22S3_0_1_4_5_7_8_9_10Val
  rw [SixDet22S4_0_1_5_7_8_9_10, SixDet22S4_0_1_4_5_7_8_10]
  all_goals decide +kernel

def SixDet22S3_0_1_5_6_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S3_0_1_5_6_7_8_9_10 : detFuel 8 SixDet22M [0, 1, 5, 6, 7, 8, 9, 10] 3 = SixDet22S3_0_1_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 7 SixDet22M [0, 1, 5, 6, 7, 8, 10] 4)) ([]) = SixDet22S3_0_1_5_6_7_8_9_10Val
  rw [SixDet22S4_0_1_5_6_7_8_10]
  all_goals decide +kernel

def SixDet22S3_0_2_3_5_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S3_0_2_3_5_7_8_9_10 : detFuel 8 SixDet22M [0, 2, 3, 5, 7, 8, 9, 10] 3 = SixDet22S3_0_2_3_5_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 7 SixDet22M [0, 3, 5, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.diag 2) (detFuel 7 SixDet22M [0, 2, 5, 7, 8, 9, 10] 4)) (addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 7 SixDet22M [0, 2, 3, 5, 7, 8, 10] 4)) ([]))) = SixDet22S3_0_2_3_5_7_8_9_10Val
  rw [SixDet22S4_0_3_5_7_8_9_10, SixDet22S4_0_2_5_7_8_9_10, SixDet22S4_0_2_3_5_7_8_10]
  all_goals decide +kernel

def SixDet22S3_0_2_4_5_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S3_0_2_4_5_7_8_9_10 : detFuel 8 SixDet22M [0, 2, 4, 5, 7, 8, 9, 10] 3 = SixDet22S3_0_2_4_5_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 7 SixDet22M [0, 4, 5, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet22M [0, 2, 5, 7, 8, 9, 10] 4)) (addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 7 SixDet22M [0, 2, 4, 5, 7, 8, 10] 4)) ([]))) = SixDet22S3_0_2_4_5_7_8_9_10Val
  rw [SixDet22S4_0_4_5_7_8_9_10, SixDet22S4_0_2_5_7_8_9_10, SixDet22S4_0_2_4_5_7_8_10]
  all_goals decide +kernel

def SixDet22S3_0_2_5_6_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S3_0_2_5_6_7_8_9_10 : detFuel 8 SixDet22M [0, 2, 5, 6, 7, 8, 9, 10] 3 = SixDet22S3_0_2_5_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 7 SixDet22M [0, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 7 SixDet22M [0, 2, 5, 6, 7, 8, 10] 4)) ([])) = SixDet22S3_0_2_5_6_7_8_9_10Val
  rw [SixDet22S4_0_5_6_7_8_9_10, SixDet22S4_0_2_5_6_7_8_10]
  all_goals decide +kernel

def SixDet22S3_0_3_4_5_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S3_0_3_4_5_7_8_9_10 : detFuel 8 SixDet22M [0, 3, 4, 5, 7, 8, 9, 10] 3 = SixDet22S3_0_3_4_5_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 2) (detFuel 7 SixDet22M [0, 4, 5, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet22M [0, 3, 5, 7, 8, 9, 10] 4)) (addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 7 SixDet22M [0, 3, 4, 5, 7, 8, 10] 4)) ([]))) = SixDet22S3_0_3_4_5_7_8_9_10Val
  rw [SixDet22S4_0_4_5_7_8_9_10, SixDet22S4_0_3_5_7_8_9_10, SixDet22S4_0_3_4_5_7_8_10]
  all_goals decide +kernel

def SixDet22S3_0_3_5_6_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S3_0_3_5_6_7_8_9_10 : detFuel 8 SixDet22M [0, 3, 5, 6, 7, 8, 9, 10] 3 = SixDet22S3_0_3_5_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 2) (detFuel 7 SixDet22M [0, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 7 SixDet22M [0, 3, 5, 6, 7, 8, 10] 4)) ([])) = SixDet22S3_0_3_5_6_7_8_9_10Val
  rw [SixDet22S4_0_5_6_7_8_9_10, SixDet22S4_0_3_5_6_7_8_10]
  all_goals decide +kernel

def SixDet22S3_0_4_5_6_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S3_0_4_5_6_7_8_9_10 : detFuel 8 SixDet22M [0, 4, 5, 6, 7, 8, 9, 10] 3 = SixDet22S3_0_4_5_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet22M [0, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 7 SixDet22M [0, 4, 5, 6, 7, 8, 10] 4)) ([])) = SixDet22S3_0_4_5_6_7_8_9_10Val
  rw [SixDet22S4_0_5_6_7_8_9_10, SixDet22S4_0_4_5_6_7_8_10]
  all_goals decide +kernel

def typedRow339 : LPoly := [(1,(0,-1,0,0,0,0))]
def typedRow340 : LPoly := [(14,(0,-1,0,0,0,0)),(-1,(0,0,0,0,-1,0))]
def typedRow341 : LPoly := [(74,(0,-1,0,0,0,0)),(-11,(0,0,0,0,-1,0))]
def typedRow342 : LPoly := [(1,(0,-1,0,0,0,-1)),(187,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(-42,(0,0,0,0,-1,0)),(1,(1,-1,0,-1,-1,0)),(-1,(1,0,0,-1,-1,0))]
def typedRow343 : LPoly := [(-1,(0,-1,0,-1,-1,0)),(6,(0,-1,0,0,0,-1)),(233,(0,-1,0,0,0,0)),(6,(0,-1,0,0,0,1)),(-1,(0,0,0,0,-1,-1)),(-67,(0,0,0,0,-1,0)),(-1,(0,0,0,0,-1,1)),(5,(1,-1,0,-1,-1,0)),(-5,(1,0,0,-1,-1,0))]
def typedRow344 : LPoly := [(-3,(0,-1,0,-1,-1,0)),(11,(0,-1,0,0,0,-1)),(130,(0,-1,0,0,0,0)),(11,(0,-1,0,0,0,1)),(-4,(0,0,0,0,-1,-1)),(-41,(0,0,0,0,-1,0)),(-4,(0,0,0,0,-1,1)),(1,(1,-1,0,-1,-1,-1)),(7,(1,-1,0,-1,-1,0)),(-1,(1,0,0,-1,-1,-1)),(-7,(1,0,0,-1,-1,0))]
def typedRow345 : LPoly := [(-1,(0,-1,0,-1,-1,-1)),(-1,(0,-1,0,-1,-1,0)),(6,(0,-1,0,0,0,-1)),(23,(0,-1,0,0,0,0)),(6,(0,-1,0,0,0,1)),(-3,(0,0,0,0,-1,-1)),(-6,(0,0,0,0,-1,0)),(-3,(0,0,0,0,-1,1)),(2,(1,-1,0,-1,-1,-1)),(2,(1,-1,0,-1,-1,0)),(-2,(1,0,0,-1,-1,-1)),(-2,(1,0,0,-1,-1,0))]
def SixDet22S3_1_2_3_5_7_8_9_10Val : UPoly := [(2,typedRow339),(3,typedRow340),(4,typedRow341),(5,typedRow342),(6,typedRow343),(7,typedRow344),(8,typedRow345)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S3_1_2_3_5_7_8_9_10 : detFuel 8 SixDet22M [1, 2, 3, 5, 7, 8, 9, 10] 3 = SixDet22S3_1_2_3_5_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 7 SixDet22M [1, 3, 5, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.diag 2) (detFuel 7 SixDet22M [1, 2, 5, 7, 8, 9, 10] 4)) (addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 7 SixDet22M [1, 2, 3, 5, 7, 8, 10] 4)) ([]))) = SixDet22S3_1_2_3_5_7_8_9_10Val
  rw [SixDet22S4_1_3_5_7_8_9_10, SixDet22S4_1_2_5_7_8_9_10, SixDet22S4_1_2_3_5_7_8_10]
  all_goals decide +kernel

def typedRow346 : LPoly := [(-1,(0,0,0,0,-1,0))]
def typedRow347 : LPoly := [(1,(0,-1,0,0,-1,0)),(1,(0,-1,0,0,0,0)),(-15,(0,0,0,0,-1,0))]
def typedRow348 : LPoly := [(11,(0,-1,0,0,-1,0)),(11,(0,-1,0,0,0,0)),(-85,(0,0,0,0,-1,0))]
def typedRow349 : LPoly := [(1,(-1,-1,0,0,-1,0)),(1,(-1,-1,0,1,0,0)),(-1,(-1,0,0,1,-1,0)),(42,(0,-1,0,0,-1,0)),(42,(0,-1,0,0,0,0)),(-1,(0,0,0,0,-1,-1)),(-229,(0,0,0,0,-1,0)),(-1,(0,0,0,0,-1,1)),(1,(1,-1,0,-1,-1,0)),(-1,(1,0,0,-1,-1,0))]
def typedRow350 : LPoly := [(7,(-1,-1,0,0,-1,0)),(5,(-1,-1,0,1,0,0)),(-5,(-1,0,0,1,-1,0)),(-1,(0,-1,0,-1,-1,0)),(1,(0,-1,0,0,-1,-1)),(67,(0,-1,0,0,-1,0)),(1,(0,-1,0,0,-1,1)),(1,(0,-1,0,0,0,-1)),(67,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(-7,(0,0,0,0,-1,-1)),(-300,(0,0,0,0,-1,0)),(-7,(0,0,0,0,-1,1)),(5,(1,-1,0,-1,-1,0)),(-5,(1,0,0,-1,-1,0))]
def typedRow351 : LPoly := [(13,(-1,-1,0,0,-1,0)),(7,(-1,-1,0,1,0,0)),(1,(-1,-1,0,1,0,1)),(-7,(-1,0,0,1,-1,0)),(-1,(-1,0,0,1,-1,1)),(-3,(0,-1,0,-1,-1,0)),(3,(0,-1,0,0,-1,-1)),(41,(0,-1,0,0,-1,0)),(3,(0,-1,0,0,-1,1)),(4,(0,-1,0,0,0,-1)),(41,(0,-1,0,0,0,0)),(4,(0,-1,0,0,0,1)),(-14,(0,0,0,0,-1,-1)),(-171,(0,0,0,0,-1,0)),(-14,(0,0,0,0,-1,1)),(1,(1,-1,0,-1,-1,-1)),(7,(1,-1,0,-1,-1,0)),(-1,(1,0,0,-1,-1,-1)),(-7,(1,0,0,-1,-1,0))]
def typedRow352 : LPoly := [(1,(-1,-1,0,0,-1,-1)),(5,(-1,-1,0,0,-1,0)),(1,(-1,-1,0,0,-1,1)),(2,(-1,-1,0,1,0,0)),(2,(-1,-1,0,1,0,1)),(-2,(-1,0,0,1,-1,0)),(-2,(-1,0,0,1,-1,1)),(-1,(0,-1,0,-1,-1,-1)),(-1,(0,-1,0,-1,-1,0)),(1,(0,-1,0,0,-1,-1)),(7,(0,-1,0,0,-1,0)),(1,(0,-1,0,0,-1,1)),(3,(0,-1,0,0,0,-1)),(6,(0,-1,0,0,0,0)),(3,(0,-1,0,0,0,1)),(-7,(0,0,0,0,-1,-1)),(-30,(0,0,0,0,-1,0)),(-7,(0,0,0,0,-1,1)),(2,(1,-1,0,-1,-1,-1)),(2,(1,-1,0,-1,-1,0))]
def typedRow353 : LPoly := [(-2,(1,0,0,-1,-1,-1)),(-2,(1,0,0,-1,-1,0))]
def typedRow354 : LPoly := (typedRow352++typedRow353)
def SixDet22S3_1_2_4_5_7_8_9_10Val : UPoly := [(2,typedRow346),(3,typedRow347),(4,typedRow348),(5,typedRow349),(6,typedRow350),(7,typedRow351),(8,typedRow354)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S3_1_2_4_5_7_8_9_10 : detFuel 8 SixDet22M [1, 2, 4, 5, 7, 8, 9, 10] 3 = SixDet22S3_1_2_4_5_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 7 SixDet22M [1, 4, 5, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet22M [1, 2, 5, 7, 8, 9, 10] 4)) (addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 7 SixDet22M [1, 2, 4, 5, 7, 8, 10] 4)) ([]))) = SixDet22S3_1_2_4_5_7_8_9_10Val
  rw [SixDet22S4_1_4_5_7_8_9_10, SixDet22S4_1_2_5_7_8_9_10, SixDet22S4_1_2_4_5_7_8_10]
  all_goals decide +kernel

def typedRow355 : LPoly := [(-1,(0,-1,0,0,-1,0))]
def typedRow356 : LPoly := [(-15,(0,-1,0,0,-1,0)),(1,(0,0,0,0,-1,0))]
def typedRow357 : LPoly := [(-85,(0,-1,0,0,-1,0)),(11,(0,0,0,0,-1,0))]
def typedRow358 : LPoly := [(-1,(-1,-1,0,0,-1,0)),(-1,(-1,-1,0,1,0,0)),(1,(-1,0,0,1,-1,0)),(-1,(0,-1,0,0,-1,-1)),(-228,(0,-1,0,0,-1,0)),(-1,(0,-1,0,0,-1,1)),(42,(0,0,0,0,-1,0)),(-1,(1,-1,0,0,-1,0)),(1,(1,0,0,0,-1,0))]
def typedRow359 : LPoly := [(-7,(-1,-1,0,0,-1,0)),(-5,(-1,-1,0,1,0,0)),(5,(-1,0,0,1,-1,0)),(-7,(0,-1,0,0,-1,-1)),(-295,(0,-1,0,0,-1,0)),(-7,(0,-1,0,0,-1,1)),(1,(0,-1,0,1,0,0)),(1,(0,0,0,0,-1,-1)),(67,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1)),(-1,(0,0,0,1,-1,0)),(-7,(1,-1,0,0,-1,0)),(7,(1,0,0,0,-1,0))]
def typedRow360 : LPoly := [(-13,(-1,-1,0,0,-1,0)),(-7,(-1,-1,0,1,0,0)),(-1,(-1,-1,0,1,0,1)),(7,(-1,0,0,1,-1,0)),(1,(-1,0,0,1,-1,1)),(-13,(0,-1,0,0,-1,-1)),(-165,(0,-1,0,0,-1,0)),(-13,(0,-1,0,0,-1,1)),(3,(0,-1,0,1,0,0)),(3,(0,0,0,0,-1,-1)),(41,(0,0,0,0,-1,0)),(3,(0,0,0,0,-1,1)),(-3,(0,0,0,1,-1,0)),(-13,(1,-1,0,0,-1,0)),(13,(1,0,0,0,-1,0))]
def typedRow361 : LPoly := [(-1,(-1,-1,0,0,-1,-1)),(-5,(-1,-1,0,0,-1,0)),(-1,(-1,-1,0,0,-1,1)),(-2,(-1,-1,0,1,0,0)),(-2,(-1,-1,0,1,0,1)),(2,(-1,0,0,1,-1,0)),(2,(-1,0,0,1,-1,1)),(-5,(0,-1,0,0,-1,-1)),(-30,(0,-1,0,0,-1,0)),(-5,(0,-1,0,0,-1,1)),(1,(0,-1,0,1,0,0)),(1,(0,-1,0,1,0,1)),(1,(0,0,0,0,-1,-1)),(7,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1)),(-1,(0,0,0,1,-1,0)),(-1,(0,0,0,1,-1,1)),(-1,(1,-1,0,0,-1,-1)),(-5,(1,-1,0,0,-1,0)),(-1,(1,-1,0,0,-1,1))]
def typedRow362 : LPoly := [(1,(1,0,0,0,-1,-1)),(5,(1,0,0,0,-1,0)),(1,(1,0,0,0,-1,1))]
def typedRow363 : LPoly := (typedRow361++typedRow362)
def SixDet22S3_1_2_5_6_7_8_9_10Val : UPoly := [(2,typedRow355),(3,typedRow356),(4,typedRow357),(5,typedRow358),(6,typedRow359),(7,typedRow360),(8,typedRow363)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S3_1_2_5_6_7_8_9_10 : detFuel 8 SixDet22M [1, 2, 5, 6, 7, 8, 9, 10] 3 = SixDet22S3_1_2_5_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 7 SixDet22M [1, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 7 SixDet22M [1, 2, 5, 6, 7, 8, 10] 4)) ([])) = SixDet22S3_1_2_5_6_7_8_9_10Val
  rw [SixDet22S4_1_5_6_7_8_9_10, SixDet22S4_1_2_5_6_7_8_10]
  all_goals decide +kernel

def typedRow364 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow365 : LPoly := [(1,(0,-1,0,0,0,0)),(-17,(0,0,0,0,0,0))]
def typedRow366 : LPoly := [(13,(0,-1,0,0,0,0)),(-113,(0,0,0,0,0,0))]
def typedRow367 : LPoly := [(1,(-1,-1,0,0,0,0)),(-1,(-1,0,0,1,0,0)),(63,(0,-1,0,0,0,0)),(-1,(0,0,0,0,0,-1)),(-377,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(1,(1,-1,0,-1,0,0)),(-1,(1,0,0,-1,0,0))]
def typedRow368 : LPoly := [(9,(-1,-1,0,0,0,0)),(-6,(-1,0,0,1,0,0)),(-1,(0,-1,0,-1,0,0)),(1,(0,-1,0,0,0,-1)),(143,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(-9,(0,0,0,0,0,-1)),(-672,(0,0,0,0,0,0)),(-9,(0,0,0,0,0,1)),(6,(1,-1,0,-1,0,0)),(-6,(1,0,0,-1,0,0))]
def typedRow369 : LPoly := [(26,(-1,-1,0,0,0,0)),(-12,(-1,0,0,1,0,0)),(-1,(-1,0,0,1,0,1)),(-4,(0,-1,0,-1,0,0)),(5,(0,-1,0,0,0,-1)),(154,(0,-1,0,0,0,0)),(5,(0,-1,0,0,0,1)),(-27,(0,0,0,0,0,-1)),(-625,(0,0,0,0,0,0)),(-27,(0,0,0,0,0,1)),(1,(1,-1,0,-1,0,-1)),(12,(1,-1,0,-1,0,0)),(-1,(1,0,0,-1,0,-1)),(-12,(1,0,0,-1,0,0))]
def typedRow370 : LPoly := [(1,(-1,-1,0,0,0,-1)),(27,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,0,1)),(-9,(-1,0,0,1,0,0)),(-3,(-1,0,0,1,0,1)),(-1,(0,-1,0,-1,0,-1)),(-4,(0,-1,0,-1,0,0)),(7,(0,-1,0,0,0,-1)),(69,(0,-1,0,0,0,0)),(7,(0,-1,0,0,0,1)),(-31,(0,0,0,0,0,-1)),(-269,(0,0,0,0,0,0)),(-31,(0,0,0,0,0,1)),(3,(1,-1,0,-1,0,-1)),(9,(1,-1,0,-1,0,0)),(-3,(1,0,0,-1,0,-1)),(-9,(1,0,0,-1,0,0))]
def typedRow371 : LPoly := [(2,(-1,-1,0,0,0,-1)),(7,(-1,-1,0,0,0,0)),(2,(-1,-1,0,0,0,1)),(-2,(-1,0,0,1,0,0)),(-2,(-1,0,0,1,0,1)),(-1,(0,-1,0,-1,0,-1)),(-1,(0,-1,0,-1,0,0)),(2,(0,-1,0,0,0,-1)),(9,(0,-1,0,0,0,0)),(2,(0,-1,0,0,0,1)),(-11,(0,0,0,0,0,-1)),(-38,(0,0,0,0,0,0)),(-11,(0,0,0,0,0,1)),(2,(1,-1,0,-1,0,-1)),(2,(1,-1,0,-1,0,0)),(-2,(1,0,0,-1,0,-1)),(-2,(1,0,0,-1,0,0))]
def SixDet22S3_1_3_4_5_7_8_9_10Val : UPoly := [(1,typedRow364),(2,typedRow365),(3,typedRow366),(4,typedRow367),(5,typedRow368),(6,typedRow369),(7,typedRow370),(8,typedRow371)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S3_1_3_4_5_7_8_9_10 : detFuel 8 SixDet22M [1, 3, 4, 5, 7, 8, 9, 10] 3 = SixDet22S3_1_3_4_5_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 2) (detFuel 7 SixDet22M [1, 4, 5, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet22M [1, 3, 5, 7, 8, 9, 10] 4)) (addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 7 SixDet22M [1, 3, 4, 5, 7, 8, 10] 4)) ([]))) = SixDet22S3_1_3_4_5_7_8_9_10Val
  rw [SixDet22S4_1_4_5_7_8_9_10, SixDet22S4_1_3_5_7_8_9_10, SixDet22S4_1_3_4_5_7_8_10]
  all_goals decide +kernel

def typedRow372 : LPoly := [(-1,(0,-1,0,0,0,0))]
def typedRow373 : LPoly := [(-17,(0,-1,0,0,0,0)),(1,(0,0,0,0,0,0))]
def typedRow374 : LPoly := [(-114,(0,-1,0,0,0,0)),(13,(0,0,0,0,0,0))]
def typedRow375 : LPoly := [(-1,(-1,-1,0,0,0,0)),(1,(-1,0,0,1,0,0)),(-1,(0,-1,0,0,0,-1)),(-386,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,0,1)),(63,(0,0,0,0,0,0)),(-1,(1,-1,0,0,0,0)),(1,(1,0,0,0,0,0))]
def typedRow376 : LPoly := [(-9,(-1,-1,0,0,0,0)),(6,(-1,0,0,1,0,0)),(-9,(0,-1,0,0,0,-1)),(-699,(0,-1,0,0,0,0)),(-9,(0,-1,0,0,0,1)),(1,(0,0,0,0,0,-1)),(143,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(-1,(0,0,0,1,0,0)),(-9,(1,-1,0,0,0,0)),(9,(1,0,0,0,0,0))]
def typedRow377 : LPoly := [(-26,(-1,-1,0,0,0,0)),(12,(-1,0,0,1,0,0)),(1,(-1,0,0,1,0,1)),(-27,(0,-1,0,0,0,-1)),(-656,(0,-1,0,0,0,0)),(-27,(0,-1,0,0,0,1)),(5,(0,0,0,0,0,-1)),(154,(0,0,0,0,0,0)),(5,(0,0,0,0,0,1)),(-4,(0,0,0,1,0,0)),(-26,(1,-1,0,0,0,0)),(26,(1,0,0,0,0,0))]
def typedRow378 : LPoly := [(-1,(-1,-1,0,0,0,-1)),(-27,(-1,-1,0,0,0,0)),(-1,(-1,-1,0,0,0,1)),(9,(-1,0,0,1,0,0)),(3,(-1,0,0,1,0,1)),(-31,(0,-1,0,0,0,-1)),(-281,(0,-1,0,0,0,0)),(-31,(0,-1,0,0,0,1)),(7,(0,0,0,0,0,-1)),(69,(0,0,0,0,0,0)),(7,(0,0,0,0,0,1)),(-4,(0,0,0,1,0,0)),(-1,(0,0,0,1,0,1)),(-1,(1,-1,0,0,0,-1)),(-27,(1,-1,0,0,0,0)),(-1,(1,-1,0,0,0,1)),(1,(1,0,0,0,0,-1)),(27,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1))]
def typedRow379 : LPoly := [(-2,(-1,-1,0,0,0,-1)),(-7,(-1,-1,0,0,0,0)),(-2,(-1,-1,0,0,0,1)),(2,(-1,0,0,1,0,0)),(2,(-1,0,0,1,0,1)),(-10,(0,-1,0,0,0,-1)),(-40,(0,-1,0,0,0,0)),(-10,(0,-1,0,0,0,1)),(2,(0,0,0,0,0,-1)),(9,(0,0,0,0,0,0)),(2,(0,0,0,0,0,1)),(-1,(0,0,0,1,0,0)),(-1,(0,0,0,1,0,1)),(-2,(1,-1,0,0,0,-1)),(-7,(1,-1,0,0,0,0)),(-2,(1,-1,0,0,0,1)),(2,(1,0,0,0,0,-1)),(7,(1,0,0,0,0,0)),(2,(1,0,0,0,0,1))]
def SixDet22S3_1_3_5_6_7_8_9_10Val : UPoly := [(1,typedRow372),(2,typedRow373),(3,typedRow374),(4,typedRow375),(5,typedRow376),(6,typedRow377),(7,typedRow378),(8,typedRow379)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S3_1_3_5_6_7_8_9_10 : detFuel 8 SixDet22M [1, 3, 5, 6, 7, 8, 9, 10] 3 = SixDet22S3_1_3_5_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 2) (detFuel 7 SixDet22M [1, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 7 SixDet22M [1, 3, 5, 6, 7, 8, 10] 4)) ([])) = SixDet22S3_1_3_5_6_7_8_9_10Val
  rw [SixDet22S4_1_5_6_7_8_9_10, SixDet22S4_1_3_5_6_7_8_10]
  all_goals decide +kernel

def typedRow380 : LPoly := [(-1,(0,-1,0,0,0,0))]
def typedRow381 : LPoly := [(-14,(0,-1,0,0,0,0)),(1,(0,0,0,0,0,0))]
def typedRow382 : LPoly := [(-1,(-1,-1,0,1,0,0)),(-1,(-1,0,0,1,0,0)),(-73,(0,-1,0,0,0,0)),(10,(0,0,0,0,0,0))]
def typedRow383 : LPoly := [(-1,(-1,-1,0,0,0,0)),(-7,(-1,-1,0,1,0,0)),(-6,(-1,0,0,1,0,0)),(-1,(0,-1,0,0,0,-1)),(-176,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,0,1)),(34,(0,0,0,0,0,0)),(1,(0,0,0,1,0,0)),(-1,(1,-1,0,0,0,0)),(1,(1,0,0,0,0,0))]
def typedRow384 : LPoly := [(-6,(-1,-1,0,0,0,0)),(-16,(-1,-1,0,1,0,0)),(-1,(-1,-1,0,1,0,1)),(-12,(-1,0,0,1,0,0)),(-1,(-1,0,0,1,0,1)),(-7,(0,-1,0,0,0,-1)),(-196,(0,-1,0,0,0,0)),(-7,(0,-1,0,0,0,1)),(-1,(0,-1,0,1,0,0)),(1,(0,0,0,0,0,-1)),(46,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(5,(0,0,0,1,0,0)),(-6,(1,-1,0,0,0,0)),(6,(1,0,0,0,0,0))]
def typedRow385 : LPoly := [(-9,(-1,-1,0,0,0,0)),(-13,(-1,-1,0,1,0,0)),(-4,(-1,-1,0,1,0,1)),(-9,(-1,0,0,1,0,0)),(-3,(-1,0,0,1,0,1)),(-13,(0,-1,0,0,0,-1)),(-86,(0,-1,0,0,0,0)),(-13,(0,-1,0,0,0,1)),(-3,(0,-1,0,1,0,0)),(3,(0,0,0,0,0,-1)),(21,(0,0,0,0,0,0)),(3,(0,0,0,0,0,1)),(7,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(-9,(1,-1,0,0,0,0)),(9,(1,0,0,0,0,0))]
def typedRow386 : LPoly := [(-1,(-1,-1,0,0,0,-1)),(-2,(-1,-1,0,0,0,0)),(-1,(-1,-1,0,0,0,1)),(-3,(-1,-1,0,1,0,0)),(-3,(-1,-1,0,1,0,1)),(-2,(-1,0,0,1,0,0)),(-2,(-1,0,0,1,0,1)),(-5,(0,-1,0,0,0,-1)),(-10,(0,-1,0,0,0,0)),(-5,(0,-1,0,0,0,1)),(-1,(0,-1,0,1,0,0)),(-1,(0,-1,0,1,0,1)),(1,(0,0,0,0,0,-1)),(2,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(2,(0,0,0,1,0,0)),(2,(0,0,0,1,0,1)),(-1,(1,-1,0,0,0,-1)),(-2,(1,-1,0,0,0,0)),(-1,(1,-1,0,0,0,1))]
def typedRow387 : LPoly := [(1,(1,0,0,0,0,-1)),(2,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1))]
def typedRow388 : LPoly := (typedRow386++typedRow387)
def SixDet22S3_1_4_5_6_7_8_9_10Val : UPoly := [(2,typedRow380),(3,typedRow381),(4,typedRow382),(5,typedRow383),(6,typedRow384),(7,typedRow385),(8,typedRow388)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S3_1_4_5_6_7_8_9_10 : detFuel 8 SixDet22M [1, 4, 5, 6, 7, 8, 9, 10] 3 = SixDet22S3_1_4_5_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet22M [1, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 7 SixDet22M [1, 4, 5, 6, 7, 8, 10] 4)) ([])) = SixDet22S3_1_4_5_6_7_8_9_10Val
  rw [SixDet22S4_1_5_6_7_8_9_10, SixDet22S4_1_4_5_6_7_8_10]
  all_goals decide +kernel

def typedRow389 : LPoly := [(1,(0,-1,0,0,0,0))]
def typedRow390 : LPoly := [(13,(0,-1,0,0,0,0)),(-1,(0,0,0,0,-1,0))]
def typedRow391 : LPoly := [(1,(-1,-1,0,0,0,0)),(63,(0,-1,0,0,0,0)),(-10,(0,0,0,0,-1,0)),(1,(1,-1,0,-1,0,0)),(1,(1,0,0,-1,-1,0))]
def typedRow392 : LPoly := [(9,(-1,-1,0,0,0,0)),(-1,(-1,0,0,0,-1,0)),(-1,(0,-1,0,-1,0,0)),(1,(0,-1,0,0,0,-1)),(143,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(-1,(0,0,0,-1,-1,0)),(-34,(0,0,0,0,-1,0)),(6,(1,-1,0,-1,0,0)),(6,(1,0,0,-1,-1,0))]
def typedRow393 : LPoly := [(26,(-1,-1,0,0,0,0)),(-6,(-1,0,0,0,-1,0)),(-4,(0,-1,0,-1,0,0)),(5,(0,-1,0,0,0,-1)),(154,(0,-1,0,0,0,0)),(5,(0,-1,0,0,0,1)),(-5,(0,0,0,-1,-1,0)),(-1,(0,0,0,0,-1,-1)),(-46,(0,0,0,0,-1,0)),(-1,(0,0,0,0,-1,1)),(1,(1,-1,0,-1,0,-1)),(12,(1,-1,0,-1,0,0)),(1,(1,0,0,-1,-1,-1)),(12,(1,0,0,-1,-1,0))]
def typedRow394 : LPoly := [(1,(-1,-1,0,0,0,-1)),(27,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,0,1)),(-9,(-1,0,0,0,-1,0)),(-1,(0,-1,0,-1,0,-1)),(-4,(0,-1,0,-1,0,0)),(7,(0,-1,0,0,0,-1)),(69,(0,-1,0,0,0,0)),(7,(0,-1,0,0,0,1)),(-1,(0,0,0,-1,-1,-1)),(-7,(0,0,0,-1,-1,0)),(-3,(0,0,0,0,-1,-1)),(-21,(0,0,0,0,-1,0)),(-3,(0,0,0,0,-1,1)),(3,(1,-1,0,-1,0,-1)),(9,(1,-1,0,-1,0,0)),(3,(1,0,0,-1,-1,-1)),(9,(1,0,0,-1,-1,0))]
def typedRow395 : LPoly := [(2,(-1,-1,0,0,0,-1)),(7,(-1,-1,0,0,0,0)),(2,(-1,-1,0,0,0,1)),(-1,(-1,0,0,0,-1,-1)),(-2,(-1,0,0,0,-1,0)),(-1,(-1,0,0,0,-1,1)),(-1,(0,-1,0,-1,0,-1)),(-1,(0,-1,0,-1,0,0)),(2,(0,-1,0,0,0,-1)),(9,(0,-1,0,0,0,0)),(2,(0,-1,0,0,0,1)),(-2,(0,0,0,-1,-1,-1)),(-2,(0,0,0,-1,-1,0)),(-1,(0,0,0,0,-1,-1)),(-2,(0,0,0,0,-1,0)),(-1,(0,0,0,0,-1,1)),(2,(1,-1,0,-1,0,-1)),(2,(1,-1,0,-1,0,0)),(2,(1,0,0,-1,-1,-1)),(2,(1,0,0,-1,-1,0))]
def SixDet22S3_2_3_4_5_7_8_9_10Val : UPoly := [(2,typedRow389),(3,typedRow390),(4,typedRow391),(5,typedRow392),(6,typedRow393),(7,typedRow394),(8,typedRow395)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S3_2_3_4_5_7_8_9_10 : detFuel 8 SixDet22M [2, 3, 4, 5, 7, 8, 9, 10] 3 = SixDet22S3_2_3_4_5_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 7 SixDet22M [3, 4, 5, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.diag 2) (detFuel 7 SixDet22M [2, 4, 5, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet22M [2, 3, 5, 7, 8, 9, 10] 4)) (addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 7 SixDet22M [2, 3, 4, 5, 7, 8, 10] 4)) ([])))) = SixDet22S3_2_3_4_5_7_8_9_10Val
  rw [SixDet22S4_3_4_5_7_8_9_10, SixDet22S4_2_4_5_7_8_9_10, SixDet22S4_2_3_5_7_8_9_10, SixDet22S4_2_3_4_5_7_8_10]
  all_goals decide +kernel

def typedRow396 : LPoly := [(-1,(0,-1,0,0,0,0))]
def typedRow397 : LPoly := [(-17,(0,-1,0,0,0,0)),(1,(0,0,0,0,-1,0))]
def typedRow398 : LPoly := [(-114,(0,-1,0,0,0,0)),(14,(0,0,0,0,-1,0))]
def typedRow399 : LPoly := [(-1,(-1,-1,0,0,0,0)),(-1,(0,-1,0,0,0,-1)),(-386,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,0,1)),(73,(0,0,0,0,-1,0)),(-1,(1,-1,0,0,0,0)),(1,(1,0,0,-1,-1,0))]
def typedRow400 : LPoly := [(-9,(-1,-1,0,0,0,0)),(1,(-1,0,0,0,-1,0)),(-9,(0,-1,0,0,0,-1)),(-699,(0,-1,0,0,0,0)),(-9,(0,-1,0,0,0,1)),(1,(0,0,0,0,-1,-1)),(176,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1)),(-9,(1,-1,0,0,0,0)),(7,(1,0,0,-1,-1,0)),(1,(1,0,0,0,-1,0))]
def typedRow401 : LPoly := [(-26,(-1,-1,0,0,0,0)),(6,(-1,0,0,0,-1,0)),(-27,(0,-1,0,0,0,-1)),(-656,(0,-1,0,0,0,0)),(-27,(0,-1,0,0,0,1)),(1,(0,0,0,-1,-1,0)),(7,(0,0,0,0,-1,-1)),(196,(0,0,0,0,-1,0)),(7,(0,0,0,0,-1,1)),(-26,(1,-1,0,0,0,0)),(1,(1,0,0,-1,-1,-1)),(16,(1,0,0,-1,-1,0)),(6,(1,0,0,0,-1,0))]
def typedRow402 : LPoly := [(-1,(-1,-1,0,0,0,-1)),(-27,(-1,-1,0,0,0,0)),(-1,(-1,-1,0,0,0,1)),(9,(-1,0,0,0,-1,0)),(-31,(0,-1,0,0,0,-1)),(-281,(0,-1,0,0,0,0)),(-31,(0,-1,0,0,0,1)),(3,(0,0,0,-1,-1,0)),(13,(0,0,0,0,-1,-1)),(86,(0,0,0,0,-1,0)),(13,(0,0,0,0,-1,1)),(-1,(1,-1,0,0,0,-1)),(-27,(1,-1,0,0,0,0)),(-1,(1,-1,0,0,0,1)),(4,(1,0,0,-1,-1,-1)),(13,(1,0,0,-1,-1,0)),(9,(1,0,0,0,-1,0))]
def typedRow403 : LPoly := [(-2,(-1,-1,0,0,0,-1)),(-7,(-1,-1,0,0,0,0)),(-2,(-1,-1,0,0,0,1)),(1,(-1,0,0,0,-1,-1)),(2,(-1,0,0,0,-1,0)),(1,(-1,0,0,0,-1,1)),(-10,(0,-1,0,0,0,-1)),(-40,(0,-1,0,0,0,0)),(-10,(0,-1,0,0,0,1)),(1,(0,0,0,-1,-1,-1)),(1,(0,0,0,-1,-1,0)),(5,(0,0,0,0,-1,-1)),(10,(0,0,0,0,-1,0)),(5,(0,0,0,0,-1,1)),(-2,(1,-1,0,0,0,-1)),(-7,(1,-1,0,0,0,0)),(-2,(1,-1,0,0,0,1)),(3,(1,0,0,-1,-1,-1)),(3,(1,0,0,-1,-1,0)),(1,(1,0,0,0,-1,-1))]
def typedRow404 : LPoly := [(2,(1,0,0,0,-1,0)),(1,(1,0,0,0,-1,1))]
def typedRow405 : LPoly := (typedRow403++typedRow404)
def SixDet22S3_2_3_5_6_7_8_9_10Val : UPoly := [(1,typedRow396),(2,typedRow397),(3,typedRow398),(4,typedRow399),(5,typedRow400),(6,typedRow401),(7,typedRow402),(8,typedRow405)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S3_2_3_5_6_7_8_9_10 : detFuel 8 SixDet22M [2, 3, 5, 6, 7, 8, 9, 10] 3 = SixDet22S3_2_3_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 7 SixDet22M [3, 5, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.diag 2) (detFuel 7 SixDet22M [2, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 7 SixDet22M [2, 3, 5, 6, 7, 8, 10] 4)) ([]))) = SixDet22S3_2_3_5_6_7_8_9_10Val
  rw [SixDet22S4_3_5_6_7_8_9_10, SixDet22S4_2_5_6_7_8_9_10, SixDet22S4_2_3_5_6_7_8_10]
  all_goals decide +kernel

def typedRow406 : LPoly := [(1,(0,0,0,0,-1,0))]
def typedRow407 : LPoly := [(-1,(0,-1,0,0,0,0)),(18,(0,0,0,0,-1,0))]
def typedRow408 : LPoly := [(-14,(0,-1,0,0,0,0)),(127,(0,0,0,0,-1,0))]
def typedRow409 : LPoly := [(-1,(-1,-1,0,1,0,0)),(1,(-1,0,0,0,-1,0)),(1,(-1,0,0,1,-1,0)),(-73,(0,-1,0,0,0,0)),(1,(0,0,0,0,-1,-1)),(449,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1)),(1,(1,0,0,-1,-1,0)),(1,(1,0,0,0,-1,0))]
def typedRow410 : LPoly := [(-1,(-1,-1,0,0,0,0)),(-7,(-1,-1,0,1,0,0)),(9,(-1,0,0,0,-1,0)),(7,(-1,0,0,1,-1,0)),(-1,(0,-1,0,0,0,-1)),(-176,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,0,1)),(10,(0,0,0,0,-1,-1)),(841,(0,0,0,0,-1,0)),(10,(0,0,0,0,-1,1)),(-1,(1,-1,0,0,0,0)),(7,(1,0,0,-1,-1,0)),(9,(1,0,0,0,-1,0))]
def typedRow411 : LPoly := [(-6,(-1,-1,0,0,0,0)),(-16,(-1,-1,0,1,0,0)),(-1,(-1,-1,0,1,0,1)),(26,(-1,0,0,0,-1,0)),(16,(-1,0,0,1,-1,0)),(1,(-1,0,0,1,-1,1)),(-7,(0,-1,0,0,0,-1)),(-196,(0,-1,0,0,0,0)),(-7,(0,-1,0,0,0,1)),(-1,(0,-1,0,1,0,0)),(1,(0,0,0,-1,-1,0)),(32,(0,0,0,0,-1,-1)),(806,(0,0,0,0,-1,0)),(32,(0,0,0,0,-1,1)),(1,(0,0,0,1,-1,0)),(-6,(1,-1,0,0,0,0)),(1,(1,0,0,-1,-1,-1)),(16,(1,0,0,-1,-1,0)),(26,(1,0,0,0,-1,0))]
def typedRow412 : LPoly := [(-9,(-1,-1,0,0,0,0)),(-13,(-1,-1,0,1,0,0)),(-4,(-1,-1,0,1,0,1)),(1,(-1,0,0,0,-1,-1)),(27,(-1,0,0,0,-1,0)),(1,(-1,0,0,0,-1,1)),(13,(-1,0,0,1,-1,0)),(4,(-1,0,0,1,-1,1)),(-13,(0,-1,0,0,0,-1)),(-86,(0,-1,0,0,0,0)),(-13,(0,-1,0,0,0,1)),(-3,(0,-1,0,1,0,0)),(3,(0,0,0,-1,-1,0)),(37,(0,0,0,0,-1,-1)),(346,(0,0,0,0,-1,0)),(37,(0,0,0,0,-1,1)),(3,(0,0,0,1,-1,0)),(-9,(1,-1,0,0,0,0)),(4,(1,0,0,-1,-1,-1)),(13,(1,0,0,-1,-1,0))]
def typedRow413 : LPoly := [(1,(1,0,0,0,-1,-1)),(27,(1,0,0,0,-1,0)),(1,(1,0,0,0,-1,1))]
def typedRow414 : LPoly := (typedRow412++typedRow413)
def typedRow415 : LPoly := [(-1,(-1,-1,0,0,0,-1)),(-2,(-1,-1,0,0,0,0)),(-1,(-1,-1,0,0,0,1)),(-3,(-1,-1,0,1,0,0)),(-3,(-1,-1,0,1,0,1)),(2,(-1,0,0,0,-1,-1)),(7,(-1,0,0,0,-1,0)),(2,(-1,0,0,0,-1,1)),(3,(-1,0,0,1,-1,0)),(3,(-1,0,0,1,-1,1)),(-5,(0,-1,0,0,0,-1)),(-10,(0,-1,0,0,0,0)),(-5,(0,-1,0,0,0,1)),(-1,(0,-1,0,1,0,0)),(-1,(0,-1,0,1,0,1)),(1,(0,0,0,-1,-1,-1)),(1,(0,0,0,-1,-1,0)),(11,(0,0,0,0,-1,-1)),(48,(0,0,0,0,-1,0)),(11,(0,0,0,0,-1,1))]
def typedRow416 : LPoly := [(1,(0,0,0,1,-1,0)),(1,(0,0,0,1,-1,1)),(-1,(1,-1,0,0,0,-1)),(-2,(1,-1,0,0,0,0)),(-1,(1,-1,0,0,0,1)),(3,(1,0,0,-1,-1,-1)),(3,(1,0,0,-1,-1,0)),(2,(1,0,0,0,-1,-1)),(7,(1,0,0,0,-1,0)),(2,(1,0,0,0,-1,1))]
def typedRow417 : LPoly := (typedRow415++typedRow416)
def SixDet22S3_2_4_5_6_7_8_9_10Val : UPoly := [(1,typedRow406),(2,typedRow407),(3,typedRow408),(4,typedRow409),(5,typedRow410),(6,typedRow411),(7,typedRow414),(8,typedRow417)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S3_2_4_5_6_7_8_9_10 : detFuel 8 SixDet22M [2, 4, 5, 6, 7, 8, 9, 10] 3 = SixDet22S3_2_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 7 SixDet22M [4, 5, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet22M [2, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 7 SixDet22M [2, 4, 5, 6, 7, 8, 10] 4)) ([]))) = SixDet22S3_2_4_5_6_7_8_9_10Val
  rw [SixDet22S4_4_5_6_7_8_9_10, SixDet22S4_2_5_6_7_8_9_10, SixDet22S4_2_4_5_6_7_8_10]
  all_goals decide +kernel

def typedRow418 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow419 : LPoly := [(20,(0,0,0,0,0,0))]
def typedRow420 : LPoly := [(161,(0,0,0,0,0,0))]
def typedRow421 : LPoly := [(1,(-1,0,0,0,0,0)),(1,(-1,0,0,1,0,0)),(1,(0,0,0,0,0,-1)),(675,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(1,(1,0,0,-1,0,0)),(1,(1,0,0,0,0,0))]
def typedRow422 : LPoly := [(11,(-1,0,0,0,0,0)),(8,(-1,0,0,1,0,0)),(12,(0,0,0,0,0,-1)),(1592,(0,0,0,0,0,0)),(12,(0,0,0,0,0,1)),(8,(1,0,0,-1,0,0)),(11,(1,0,0,0,0,0))]
def typedRow423 : LPoly := [(42,(-1,0,0,0,0,0)),(23,(-1,0,0,1,0,0)),(1,(-1,0,0,1,0,1)),(1,(0,0,0,-1,0,0)),(51,(0,0,0,0,0,-1)),(2125,(0,0,0,0,0,0)),(51,(0,0,0,0,0,1)),(1,(0,0,0,1,0,0)),(1,(1,0,0,-1,0,-1)),(23,(1,0,0,-1,0,0)),(42,(1,0,0,0,0,0))]
def typedRow424 : LPoly := [(1,(-1,0,0,0,0,-1)),(68,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1)),(29,(-1,0,0,1,0,0)),(5,(-1,0,0,1,0,1)),(4,(0,0,0,-1,0,0)),(94,(0,0,0,0,0,-1)),(1528,(0,0,0,0,0,0)),(94,(0,0,0,0,0,1)),(4,(0,0,0,1,0,0)),(5,(1,0,0,-1,0,-1)),(29,(1,0,0,-1,0,0)),(1,(1,0,0,0,0,-1)),(68,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1))]
def typedRow425 : LPoly := [(4,(-1,0,0,0,0,-1)),(45,(-1,0,0,0,0,0)),(4,(-1,0,0,0,0,1)),(16,(-1,0,0,1,0,0)),(7,(-1,0,0,1,0,1)),(1,(0,0,0,-1,0,-1)),(4,(0,0,0,-1,0,0)),(72,(0,0,0,0,0,-1)),(520,(0,0,0,0,0,0)),(72,(0,0,0,0,0,1)),(4,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(7,(1,0,0,-1,0,-1)),(16,(1,0,0,-1,0,0)),(4,(1,0,0,0,0,-1)),(45,(1,0,0,0,0,0)),(4,(1,0,0,0,0,1))]
def typedRow426 : LPoly := [(3,(-1,0,0,0,0,-1)),(9,(-1,0,0,0,0,0)),(3,(-1,0,0,0,0,1)),(3,(-1,0,0,1,0,0)),(3,(-1,0,0,1,0,1)),(1,(0,0,0,-1,0,-1)),(1,(0,0,0,-1,0,0)),(17,(0,0,0,0,0,-1)),(60,(0,0,0,0,0,0)),(17,(0,0,0,0,0,1)),(1,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(3,(1,0,0,-1,0,-1)),(3,(1,0,0,-1,0,0)),(3,(1,0,0,0,0,-1)),(9,(1,0,0,0,0,0)),(3,(1,0,0,0,0,1))]
def SixDet22S3_3_4_5_6_7_8_9_10Val : UPoly := [(0,typedRow418),(1,typedRow419),(2,typedRow420),(3,typedRow421),(4,typedRow422),(5,typedRow423),(6,typedRow424),(7,typedRow425),(8,typedRow426)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S3_3_4_5_6_7_8_9_10 : detFuel 8 SixDet22M [3, 4, 5, 6, 7, 8, 9, 10] 3 = SixDet22S3_3_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.diag 2) (detFuel 7 SixDet22M [4, 5, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet22M [3, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 7 SixDet22M [3, 4, 5, 6, 7, 8, 10] 4)) ([]))) = SixDet22S3_3_4_5_6_7_8_9_10Val
  rw [SixDet22S4_4_5_6_7_8_9_10, SixDet22S4_3_5_6_7_8_9_10, SixDet22S4_3_4_5_6_7_8_10]
  all_goals decide +kernel

def typedRow427 : LPoly := [(-1,(0,0,-1,0,0,0))]
def typedRow428 : LPoly := [(1,(0,-1,-1,0,0,0)),(-17,(0,0,-1,0,0,0))]
def typedRow429 : LPoly := [(13,(0,-1,-1,0,0,0)),(-113,(0,0,-1,0,0,0))]
def typedRow430 : LPoly := [(1,(-1,-1,-1,0,0,0)),(-1,(-1,0,-1,1,0,0)),(63,(0,-1,-1,0,0,0)),(-1,(0,0,-1,0,0,-1)),(-377,(0,0,-1,0,0,0)),(-1,(0,0,-1,0,0,1)),(1,(1,-1,-1,-1,0,0)),(-1,(1,0,-1,-1,0,0))]
def typedRow431 : LPoly := [(9,(-1,-1,-1,0,0,0)),(-6,(-1,0,-1,1,0,0)),(-1,(0,-1,-1,-1,0,0)),(1,(0,-1,-1,0,0,-1)),(143,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1)),(-9,(0,0,-1,0,0,-1)),(-672,(0,0,-1,0,0,0)),(-9,(0,0,-1,0,0,1)),(6,(1,-1,-1,-1,0,0)),(-6,(1,0,-1,-1,0,0))]
def typedRow432 : LPoly := [(26,(-1,-1,-1,0,0,0)),(-12,(-1,0,-1,1,0,0)),(-1,(-1,0,-1,1,0,1)),(-4,(0,-1,-1,-1,0,0)),(5,(0,-1,-1,0,0,-1)),(154,(0,-1,-1,0,0,0)),(5,(0,-1,-1,0,0,1)),(-27,(0,0,-1,0,0,-1)),(-625,(0,0,-1,0,0,0)),(-27,(0,0,-1,0,0,1)),(1,(1,-1,-1,-1,0,-1)),(12,(1,-1,-1,-1,0,0)),(-1,(1,0,-1,-1,0,-1)),(-12,(1,0,-1,-1,0,0))]
def typedRow433 : LPoly := [(1,(-1,-1,-1,0,0,-1)),(27,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,0,0,1)),(-9,(-1,0,-1,1,0,0)),(-3,(-1,0,-1,1,0,1)),(-1,(0,-1,-1,-1,0,-1)),(-4,(0,-1,-1,-1,0,0)),(7,(0,-1,-1,0,0,-1)),(69,(0,-1,-1,0,0,0)),(7,(0,-1,-1,0,0,1)),(-31,(0,0,-1,0,0,-1)),(-269,(0,0,-1,0,0,0)),(-31,(0,0,-1,0,0,1)),(3,(1,-1,-1,-1,0,-1)),(9,(1,-1,-1,-1,0,0)),(-3,(1,0,-1,-1,0,-1)),(-9,(1,0,-1,-1,0,0))]
def typedRow434 : LPoly := [(2,(-1,-1,-1,0,0,-1)),(7,(-1,-1,-1,0,0,0)),(2,(-1,-1,-1,0,0,1)),(-2,(-1,0,-1,1,0,0)),(-2,(-1,0,-1,1,0,1)),(-1,(0,-1,-1,-1,0,-1)),(-1,(0,-1,-1,-1,0,0)),(2,(0,-1,-1,0,0,-1)),(9,(0,-1,-1,0,0,0)),(2,(0,-1,-1,0,0,1)),(-11,(0,0,-1,0,0,-1)),(-38,(0,0,-1,0,0,0)),(-11,(0,0,-1,0,0,1)),(2,(1,-1,-1,-1,0,-1)),(2,(1,-1,-1,-1,0,0)),(-2,(1,0,-1,-1,0,-1)),(-2,(1,0,-1,-1,0,0))]
def SixDet22S2_0_1_3_4_5_7_8_9_10Val : UPoly := [(2,typedRow427),(3,typedRow428),(4,typedRow429),(5,typedRow430),(6,typedRow431),(7,typedRow432),(8,typedRow433),(9,typedRow434)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S2_0_1_3_4_5_7_8_9_10 : detFuel 9 SixDet22M [0, 1, 3, 4, 5, 7, 8, 9, 10] 2 = SixDet22S2_0_1_3_4_5_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, -1, 0, 0, 0)) (detFuel 8 SixDet22M [1, 3, 4, 5, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet22M [0, 3, 4, 5, 7, 8, 9, 10] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 1, 0)) (detFuel 8 SixDet22M [0, 1, 4, 5, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.off (0, 1, 0, 0, 0, 0)) (detFuel 8 SixDet22M [0, 1, 3, 5, 7, 8, 9, 10] 3))) ([])))) = SixDet22S2_0_1_3_4_5_7_8_9_10Val
  rw [SixDet22S3_1_3_4_5_7_8_9_10, SixDet22S3_0_3_4_5_7_8_9_10, SixDet22S3_0_1_4_5_7_8_9_10, SixDet22S3_0_1_3_5_7_8_9_10]
  all_goals decide +kernel

def typedRow435 : LPoly := [(-1,(0,-1,-1,0,0,0))]
def typedRow436 : LPoly := [(-17,(0,-1,-1,0,0,0)),(1,(0,0,-1,0,0,0))]
def typedRow437 : LPoly := [(-114,(0,-1,-1,0,0,0)),(13,(0,0,-1,0,0,0))]
def typedRow438 : LPoly := [(-1,(-1,-1,-1,0,0,0)),(1,(-1,0,-1,1,0,0)),(-1,(0,-1,-1,0,0,-1)),(-386,(0,-1,-1,0,0,0)),(-1,(0,-1,-1,0,0,1)),(63,(0,0,-1,0,0,0)),(-1,(1,-1,-1,0,0,0)),(1,(1,0,-1,0,0,0))]
def typedRow439 : LPoly := [(-9,(-1,-1,-1,0,0,0)),(6,(-1,0,-1,1,0,0)),(-9,(0,-1,-1,0,0,-1)),(-699,(0,-1,-1,0,0,0)),(-9,(0,-1,-1,0,0,1)),(1,(0,0,-1,0,0,-1)),(143,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(-1,(0,0,-1,1,0,0)),(-9,(1,-1,-1,0,0,0)),(9,(1,0,-1,0,0,0))]
def typedRow440 : LPoly := [(-26,(-1,-1,-1,0,0,0)),(12,(-1,0,-1,1,0,0)),(1,(-1,0,-1,1,0,1)),(-27,(0,-1,-1,0,0,-1)),(-656,(0,-1,-1,0,0,0)),(-27,(0,-1,-1,0,0,1)),(5,(0,0,-1,0,0,-1)),(154,(0,0,-1,0,0,0)),(5,(0,0,-1,0,0,1)),(-4,(0,0,-1,1,0,0)),(-26,(1,-1,-1,0,0,0)),(26,(1,0,-1,0,0,0))]
def typedRow441 : LPoly := [(-1,(-1,-1,-1,0,0,-1)),(-27,(-1,-1,-1,0,0,0)),(-1,(-1,-1,-1,0,0,1)),(9,(-1,0,-1,1,0,0)),(3,(-1,0,-1,1,0,1)),(-31,(0,-1,-1,0,0,-1)),(-281,(0,-1,-1,0,0,0)),(-31,(0,-1,-1,0,0,1)),(7,(0,0,-1,0,0,-1)),(69,(0,0,-1,0,0,0)),(7,(0,0,-1,0,0,1)),(-4,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,0,1)),(-1,(1,-1,-1,0,0,-1)),(-27,(1,-1,-1,0,0,0)),(-1,(1,-1,-1,0,0,1)),(1,(1,0,-1,0,0,-1)),(27,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1))]
def typedRow442 : LPoly := [(-2,(-1,-1,-1,0,0,-1)),(-7,(-1,-1,-1,0,0,0)),(-2,(-1,-1,-1,0,0,1)),(2,(-1,0,-1,1,0,0)),(2,(-1,0,-1,1,0,1)),(-10,(0,-1,-1,0,0,-1)),(-40,(0,-1,-1,0,0,0)),(-10,(0,-1,-1,0,0,1)),(2,(0,0,-1,0,0,-1)),(9,(0,0,-1,0,0,0)),(2,(0,0,-1,0,0,1)),(-1,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,0,1)),(-2,(1,-1,-1,0,0,-1)),(-7,(1,-1,-1,0,0,0)),(-2,(1,-1,-1,0,0,1)),(2,(1,0,-1,0,0,-1)),(7,(1,0,-1,0,0,0)),(2,(1,0,-1,0,0,1))]
def SixDet22S2_0_1_3_5_6_7_8_9_10Val : UPoly := [(2,typedRow435),(3,typedRow436),(4,typedRow437),(5,typedRow438),(6,typedRow439),(7,typedRow440),(8,typedRow441),(9,typedRow442)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S2_0_1_3_5_6_7_8_9_10 : detFuel 9 SixDet22M [0, 1, 3, 5, 6, 7, 8, 9, 10] 2 = SixDet22S2_0_1_3_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, -1, 0, 0, 0)) (detFuel 8 SixDet22M [1, 3, 5, 6, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet22M [0, 3, 5, 6, 7, 8, 9, 10] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 1, 0)) (detFuel 8 SixDet22M [0, 1, 5, 6, 7, 8, 9, 10] 3)) ([]))) = SixDet22S2_0_1_3_5_6_7_8_9_10Val
  rw [SixDet22S3_1_3_5_6_7_8_9_10, SixDet22S3_0_3_5_6_7_8_9_10, SixDet22S3_0_1_5_6_7_8_9_10]
  all_goals decide +kernel

def typedRow443 : LPoly := [(1,(0,-1,-1,0,0,0))]
def typedRow444 : LPoly := [(13,(0,-1,-1,0,0,0)),(-1,(0,0,-1,0,-1,0))]
def typedRow445 : LPoly := [(1,(-1,-1,-1,0,0,0)),(63,(0,-1,-1,0,0,0)),(-10,(0,0,-1,0,-1,0)),(1,(1,-1,-1,-1,0,0)),(1,(1,0,-1,-1,-1,0))]
def typedRow446 : LPoly := [(9,(-1,-1,-1,0,0,0)),(-1,(-1,0,-1,0,-1,0)),(-1,(0,-1,-1,-1,0,0)),(1,(0,-1,-1,0,0,-1)),(143,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1)),(-1,(0,0,-1,-1,-1,0)),(-34,(0,0,-1,0,-1,0)),(6,(1,-1,-1,-1,0,0)),(6,(1,0,-1,-1,-1,0))]
def typedRow447 : LPoly := [(26,(-1,-1,-1,0,0,0)),(-6,(-1,0,-1,0,-1,0)),(-4,(0,-1,-1,-1,0,0)),(5,(0,-1,-1,0,0,-1)),(154,(0,-1,-1,0,0,0)),(5,(0,-1,-1,0,0,1)),(-5,(0,0,-1,-1,-1,0)),(-1,(0,0,-1,0,-1,-1)),(-46,(0,0,-1,0,-1,0)),(-1,(0,0,-1,0,-1,1)),(1,(1,-1,-1,-1,0,-1)),(12,(1,-1,-1,-1,0,0)),(1,(1,0,-1,-1,-1,-1)),(12,(1,0,-1,-1,-1,0))]
def typedRow448 : LPoly := [(1,(-1,-1,-1,0,0,-1)),(27,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,0,0,1)),(-9,(-1,0,-1,0,-1,0)),(-1,(0,-1,-1,-1,0,-1)),(-4,(0,-1,-1,-1,0,0)),(7,(0,-1,-1,0,0,-1)),(69,(0,-1,-1,0,0,0)),(7,(0,-1,-1,0,0,1)),(-1,(0,0,-1,-1,-1,-1)),(-7,(0,0,-1,-1,-1,0)),(-3,(0,0,-1,0,-1,-1)),(-21,(0,0,-1,0,-1,0)),(-3,(0,0,-1,0,-1,1)),(3,(1,-1,-1,-1,0,-1)),(9,(1,-1,-1,-1,0,0)),(3,(1,0,-1,-1,-1,-1)),(9,(1,0,-1,-1,-1,0))]
def typedRow449 : LPoly := [(2,(-1,-1,-1,0,0,-1)),(7,(-1,-1,-1,0,0,0)),(2,(-1,-1,-1,0,0,1)),(-1,(-1,0,-1,0,-1,-1)),(-2,(-1,0,-1,0,-1,0)),(-1,(-1,0,-1,0,-1,1)),(-1,(0,-1,-1,-1,0,-1)),(-1,(0,-1,-1,-1,0,0)),(2,(0,-1,-1,0,0,-1)),(9,(0,-1,-1,0,0,0)),(2,(0,-1,-1,0,0,1)),(-2,(0,0,-1,-1,-1,-1)),(-2,(0,0,-1,-1,-1,0)),(-1,(0,0,-1,0,-1,-1)),(-2,(0,0,-1,0,-1,0)),(-1,(0,0,-1,0,-1,1)),(2,(1,-1,-1,-1,0,-1)),(2,(1,-1,-1,-1,0,0)),(2,(1,0,-1,-1,-1,-1)),(2,(1,0,-1,-1,-1,0))]
def SixDet22S2_0_2_3_4_5_7_8_9_10Val : UPoly := [(3,typedRow443),(4,typedRow444),(5,typedRow445),(6,typedRow446),(7,typedRow447),(8,typedRow448),(9,typedRow449)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S2_0_2_3_4_5_7_8_9_10 : detFuel 9 SixDet22M [0, 2, 3, 4, 5, 7, 8, 9, 10] 2 = SixDet22S2_0_2_3_4_5_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, -1, 0, 0, 0)) (detFuel 8 SixDet22M [2, 3, 4, 5, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 8 SixDet22M [0, 3, 4, 5, 7, 8, 9, 10] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 1, 0)) (detFuel 8 SixDet22M [0, 2, 4, 5, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.off (0, 1, 0, 0, 0, 0)) (detFuel 8 SixDet22M [0, 2, 3, 5, 7, 8, 9, 10] 3))) ([])))) = SixDet22S2_0_2_3_4_5_7_8_9_10Val
  rw [SixDet22S3_2_3_4_5_7_8_9_10, SixDet22S3_0_3_4_5_7_8_9_10, SixDet22S3_0_2_4_5_7_8_9_10, SixDet22S3_0_2_3_5_7_8_9_10]
  all_goals decide +kernel

def typedRow450 : LPoly := [(-1,(0,-1,-1,0,0,0))]
def typedRow451 : LPoly := [(-17,(0,-1,-1,0,0,0)),(1,(0,0,-1,0,-1,0))]
def typedRow452 : LPoly := [(-114,(0,-1,-1,0,0,0)),(14,(0,0,-1,0,-1,0))]
def typedRow453 : LPoly := [(-1,(-1,-1,-1,0,0,0)),(-1,(0,-1,-1,0,0,-1)),(-386,(0,-1,-1,0,0,0)),(-1,(0,-1,-1,0,0,1)),(73,(0,0,-1,0,-1,0)),(-1,(1,-1,-1,0,0,0)),(1,(1,0,-1,-1,-1,0))]
def typedRow454 : LPoly := [(-9,(-1,-1,-1,0,0,0)),(1,(-1,0,-1,0,-1,0)),(-9,(0,-1,-1,0,0,-1)),(-699,(0,-1,-1,0,0,0)),(-9,(0,-1,-1,0,0,1)),(1,(0,0,-1,0,-1,-1)),(176,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,-1,1)),(-9,(1,-1,-1,0,0,0)),(7,(1,0,-1,-1,-1,0)),(1,(1,0,-1,0,-1,0))]
def typedRow455 : LPoly := [(-26,(-1,-1,-1,0,0,0)),(6,(-1,0,-1,0,-1,0)),(-27,(0,-1,-1,0,0,-1)),(-656,(0,-1,-1,0,0,0)),(-27,(0,-1,-1,0,0,1)),(1,(0,0,-1,-1,-1,0)),(7,(0,0,-1,0,-1,-1)),(196,(0,0,-1,0,-1,0)),(7,(0,0,-1,0,-1,1)),(-26,(1,-1,-1,0,0,0)),(1,(1,0,-1,-1,-1,-1)),(16,(1,0,-1,-1,-1,0)),(6,(1,0,-1,0,-1,0))]
def typedRow456 : LPoly := [(-1,(-1,-1,-1,0,0,-1)),(-27,(-1,-1,-1,0,0,0)),(-1,(-1,-1,-1,0,0,1)),(9,(-1,0,-1,0,-1,0)),(-31,(0,-1,-1,0,0,-1)),(-281,(0,-1,-1,0,0,0)),(-31,(0,-1,-1,0,0,1)),(3,(0,0,-1,-1,-1,0)),(13,(0,0,-1,0,-1,-1)),(86,(0,0,-1,0,-1,0)),(13,(0,0,-1,0,-1,1)),(-1,(1,-1,-1,0,0,-1)),(-27,(1,-1,-1,0,0,0)),(-1,(1,-1,-1,0,0,1)),(4,(1,0,-1,-1,-1,-1)),(13,(1,0,-1,-1,-1,0)),(9,(1,0,-1,0,-1,0))]
def typedRow457 : LPoly := [(-2,(-1,-1,-1,0,0,-1)),(-7,(-1,-1,-1,0,0,0)),(-2,(-1,-1,-1,0,0,1)),(1,(-1,0,-1,0,-1,-1)),(2,(-1,0,-1,0,-1,0)),(1,(-1,0,-1,0,-1,1)),(-10,(0,-1,-1,0,0,-1)),(-40,(0,-1,-1,0,0,0)),(-10,(0,-1,-1,0,0,1)),(1,(0,0,-1,-1,-1,-1)),(1,(0,0,-1,-1,-1,0)),(5,(0,0,-1,0,-1,-1)),(10,(0,0,-1,0,-1,0)),(5,(0,0,-1,0,-1,1)),(-2,(1,-1,-1,0,0,-1)),(-7,(1,-1,-1,0,0,0)),(-2,(1,-1,-1,0,0,1)),(3,(1,0,-1,-1,-1,-1)),(3,(1,0,-1,-1,-1,0)),(1,(1,0,-1,0,-1,-1))]
def typedRow458 : LPoly := [(2,(1,0,-1,0,-1,0)),(1,(1,0,-1,0,-1,1))]
def typedRow459 : LPoly := (typedRow457++typedRow458)
def SixDet22S2_0_2_3_5_6_7_8_9_10Val : UPoly := [(2,typedRow450),(3,typedRow451),(4,typedRow452),(5,typedRow453),(6,typedRow454),(7,typedRow455),(8,typedRow456),(9,typedRow459)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S2_0_2_3_5_6_7_8_9_10 : detFuel 9 SixDet22M [0, 2, 3, 5, 6, 7, 8, 9, 10] 2 = SixDet22S2_0_2_3_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, -1, 0, 0, 0)) (detFuel 8 SixDet22M [2, 3, 5, 6, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 8 SixDet22M [0, 3, 5, 6, 7, 8, 9, 10] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 1, 0)) (detFuel 8 SixDet22M [0, 2, 5, 6, 7, 8, 9, 10] 3)) ([]))) = SixDet22S2_0_2_3_5_6_7_8_9_10Val
  rw [SixDet22S3_2_3_5_6_7_8_9_10, SixDet22S3_0_3_5_6_7_8_9_10, SixDet22S3_0_2_5_6_7_8_9_10]
  all_goals decide +kernel

def typedRow460 : LPoly := [(1,(0,0,-1,0,0,0))]
def typedRow461 : LPoly := [(20,(0,0,-1,0,0,0))]
def typedRow462 : LPoly := [(161,(0,0,-1,0,0,0))]
def typedRow463 : LPoly := [(1,(-1,0,-1,0,0,0)),(1,(-1,0,-1,1,0,0)),(1,(0,0,-1,0,0,-1)),(675,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(1,(1,0,-1,-1,0,0)),(1,(1,0,-1,0,0,0))]
def typedRow464 : LPoly := [(11,(-1,0,-1,0,0,0)),(8,(-1,0,-1,1,0,0)),(12,(0,0,-1,0,0,-1)),(1592,(0,0,-1,0,0,0)),(12,(0,0,-1,0,0,1)),(8,(1,0,-1,-1,0,0)),(11,(1,0,-1,0,0,0))]
def typedRow465 : LPoly := [(42,(-1,0,-1,0,0,0)),(23,(-1,0,-1,1,0,0)),(1,(-1,0,-1,1,0,1)),(1,(0,0,-1,-1,0,0)),(51,(0,0,-1,0,0,-1)),(2125,(0,0,-1,0,0,0)),(51,(0,0,-1,0,0,1)),(1,(0,0,-1,1,0,0)),(1,(1,0,-1,-1,0,-1)),(23,(1,0,-1,-1,0,0)),(42,(1,0,-1,0,0,0))]
def typedRow466 : LPoly := [(1,(-1,0,-1,0,0,-1)),(68,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,0,1)),(29,(-1,0,-1,1,0,0)),(5,(-1,0,-1,1,0,1)),(4,(0,0,-1,-1,0,0)),(94,(0,0,-1,0,0,-1)),(1528,(0,0,-1,0,0,0)),(94,(0,0,-1,0,0,1)),(4,(0,0,-1,1,0,0)),(5,(1,0,-1,-1,0,-1)),(29,(1,0,-1,-1,0,0)),(1,(1,0,-1,0,0,-1)),(68,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1))]
def typedRow467 : LPoly := [(4,(-1,0,-1,0,0,-1)),(45,(-1,0,-1,0,0,0)),(4,(-1,0,-1,0,0,1)),(16,(-1,0,-1,1,0,0)),(7,(-1,0,-1,1,0,1)),(1,(0,0,-1,-1,0,-1)),(4,(0,0,-1,-1,0,0)),(72,(0,0,-1,0,0,-1)),(520,(0,0,-1,0,0,0)),(72,(0,0,-1,0,0,1)),(4,(0,0,-1,1,0,0)),(1,(0,0,-1,1,0,1)),(7,(1,0,-1,-1,0,-1)),(16,(1,0,-1,-1,0,0)),(4,(1,0,-1,0,0,-1)),(45,(1,0,-1,0,0,0)),(4,(1,0,-1,0,0,1))]
def typedRow468 : LPoly := [(3,(-1,0,-1,0,0,-1)),(9,(-1,0,-1,0,0,0)),(3,(-1,0,-1,0,0,1)),(3,(-1,0,-1,1,0,0)),(3,(-1,0,-1,1,0,1)),(1,(0,0,-1,-1,0,-1)),(1,(0,0,-1,-1,0,0)),(17,(0,0,-1,0,0,-1)),(60,(0,0,-1,0,0,0)),(17,(0,0,-1,0,0,1)),(1,(0,0,-1,1,0,0)),(1,(0,0,-1,1,0,1)),(3,(1,0,-1,-1,0,-1)),(3,(1,0,-1,-1,0,0)),(3,(1,0,-1,0,0,-1)),(9,(1,0,-1,0,0,0)),(3,(1,0,-1,0,0,1))]
def SixDet22S2_0_3_4_5_6_7_8_9_10Val : UPoly := [(1,typedRow460),(2,typedRow461),(3,typedRow462),(4,typedRow463),(5,typedRow464),(6,typedRow465),(7,typedRow466),(8,typedRow467),(9,typedRow468)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S2_0_3_4_5_6_7_8_9_10 : detFuel 9 SixDet22M [0, 3, 4, 5, 6, 7, 8, 9, 10] 2 = SixDet22S2_0_3_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, -1, 0, 0, 0)) (detFuel 8 SixDet22M [3, 4, 5, 6, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 1, 0)) (detFuel 8 SixDet22M [0, 4, 5, 6, 7, 8, 9, 10] 3))) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0, 0)) (detFuel 8 SixDet22M [0, 3, 5, 6, 7, 8, 9, 10] 3)) ([]))) = SixDet22S2_0_3_4_5_6_7_8_9_10Val
  rw [SixDet22S3_3_4_5_6_7_8_9_10, SixDet22S3_0_4_5_6_7_8_9_10, SixDet22S3_0_3_5_6_7_8_9_10]
  all_goals decide +kernel

def typedRow469 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow470 : LPoly := [(-1,(0,-1,0,0,0,0)),(20,(0,0,0,0,0,0))]
def typedRow471 : LPoly := [(-15,(0,-1,0,0,0,0)),(162,(0,0,0,0,0,0))]
def typedRow472 : LPoly := [(-1,(-1,-1,0,0,0,0)),(1,(-1,0,0,1,0,0)),(-88,(0,-1,0,0,0,0)),(1,(0,-1,0,0,1,0)),(-1,(0,0,0,0,-1,0)),(1,(0,0,0,0,0,-1)),(687,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(1,(0,1,0,0,-1,0)),(-1,(1,-1,0,-1,0,0)),(1,(1,0,0,-1,0,0))]
def typedRow473 : LPoly := [(-11,(-1,-1,0,0,0,0)),(9,(-1,0,0,1,0,0)),(1,(0,-1,0,-1,0,0)),(-1,(0,-1,0,0,0,-1)),(-258,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,0,1)),(11,(0,-1,0,0,1,0)),(-10,(0,0,0,0,-1,0)),(12,(0,0,0,0,0,-1)),(1644,(0,0,0,0,0,0)),(12,(0,0,0,0,0,1)),(11,(0,1,0,0,-1,0)),(-8,(1,-1,0,-1,0,0)),(1,(1,0,0,-1,-1,0)),(9,(1,0,0,-1,0,0))]
def typedRow474 : LPoly := [(-43,(-1,-1,0,0,0,0)),(1,(-1,-1,0,1,1,0)),(-1,(-1,0,0,0,-1,0)),(29,(-1,0,0,1,0,0)),(1,(-1,0,0,1,0,1)),(6,(0,-1,0,-1,0,0)),(-7,(0,-1,0,0,0,-1)),(-398,(0,-1,0,0,0,0)),(-7,(0,-1,0,0,0,1)),(42,(0,-1,0,0,1,0)),(-1,(0,0,0,-1,-1,0)),(-34,(0,0,0,0,-1,0)),(52,(0,0,0,0,0,-1)),(2225,(0,0,0,0,0,0)),(52,(0,0,0,0,0,1)),(42,(0,1,0,0,-1,0)),(-1,(1,-1,0,-1,0,-1)),(-23,(1,-1,0,-1,0,0)),(5,(1,0,0,-1,-1,0)),(1,(1,0,0,-1,0,-1))]
def typedRow475 : LPoly := [(29,(1,0,0,-1,0,0)),(1,(1,1,0,-1,-1,0))]
def typedRow476 : LPoly := (typedRow474++typedRow475)
def typedRow477 : LPoly := [(-1,(-1,-1,0,0,0,-1)),(-72,(-1,-1,0,0,0,0)),(-1,(-1,-1,0,0,0,1)),(5,(-1,-1,0,1,1,0)),(-6,(-1,0,0,0,-1,0)),(40,(-1,0,0,1,0,0)),(6,(-1,0,0,1,0,1)),(1,(0,-1,0,-1,0,-1)),(11,(0,-1,0,-1,0,0)),(-16,(0,-1,0,0,0,-1)),(-310,(0,-1,0,0,0,0)),(-16,(0,-1,0,0,0,1)),(1,(0,-1,0,0,1,-1)),(67,(0,-1,0,0,1,0)),(1,(0,-1,0,0,1,1)),(-4,(0,0,0,-1,-1,0)),(-1,(0,0,0,0,-1,-1)),(-46,(0,0,0,0,-1,0)),(-1,(0,0,0,0,-1,1)),(99,(0,0,0,0,0,-1))]
def typedRow478 : LPoly := [(1611,(0,0,0,0,0,0)),(99,(0,0,0,0,0,1)),(1,(0,1,0,0,-1,-1)),(67,(0,1,0,0,-1,0)),(1,(0,1,0,0,-1,1)),(-5,(1,-1,0,-1,0,-1)),(-28,(1,-1,0,-1,0,0)),(1,(1,0,0,-1,-1,-1)),(7,(1,0,0,-1,-1,0)),(6,(1,0,0,-1,0,-1)),(40,(1,0,0,-1,0,0)),(5,(1,1,0,-1,-1,0))]
def typedRow479 : LPoly := (typedRow477++typedRow478)
def typedRow480 : LPoly := [(-4,(-1,-1,0,0,0,-1)),(-48,(-1,-1,0,0,0,0)),(-4,(-1,-1,0,0,0,1)),(7,(-1,-1,0,1,1,0)),(1,(-1,-1,0,1,1,1)),(-9,(-1,0,0,0,-1,0)),(22,(-1,0,0,1,0,0)),(10,(-1,0,0,1,0,1)),(3,(0,-1,0,-1,0,-1)),(6,(0,-1,0,-1,0,0)),(-13,(0,-1,0,0,0,-1)),(-106,(0,-1,0,0,0,0)),(-13,(0,-1,0,0,0,1)),(4,(0,-1,0,0,1,-1)),(41,(0,-1,0,0,1,0)),(4,(0,-1,0,0,1,1)),(-1,(0,0,0,-1,-1,-1)),(-4,(0,0,0,-1,-1,0)),(-3,(0,0,0,0,-1,-1)),(-21,(0,0,0,0,-1,0))]
def typedRow481 : LPoly := [(-3,(0,0,0,0,-1,1)),(79,(0,0,0,0,0,-1)),(544,(0,0,0,0,0,0)),(79,(0,0,0,0,0,1)),(4,(0,1,0,0,-1,-1)),(41,(0,1,0,0,-1,0)),(4,(0,1,0,0,-1,1)),(-7,(1,-1,0,-1,0,-1)),(-13,(1,-1,0,-1,0,0)),(2,(1,0,0,-1,-1,-1)),(2,(1,0,0,-1,-1,0)),(10,(1,0,0,-1,0,-1)),(22,(1,0,0,-1,0,0)),(1,(1,1,0,-1,-1,-1)),(7,(1,1,0,-1,-1,0))]
def typedRow482 : LPoly := (typedRow480++typedRow481)
def typedRow483 : LPoly := [(-3,(-1,-1,0,0,0,-1)),(-9,(-1,-1,0,0,0,0)),(-3,(-1,-1,0,0,0,1)),(2,(-1,-1,0,1,1,0)),(2,(-1,-1,0,1,1,1)),(-1,(-1,0,0,0,-1,-1)),(-2,(-1,0,0,0,-1,0)),(-1,(-1,0,0,0,-1,1)),(4,(-1,0,0,1,0,0)),(4,(-1,0,0,1,0,1)),(1,(0,-1,0,-1,0,-1)),(1,(0,-1,0,-1,0,0)),(-3,(0,-1,0,0,0,-1)),(-11,(0,-1,0,0,0,0)),(-3,(0,-1,0,0,0,1)),(3,(0,-1,0,0,1,-1)),(6,(0,-1,0,0,1,0)),(3,(0,-1,0,0,1,1)),(-1,(0,0,0,-1,-1,-1)),(-1,(0,0,0,-1,-1,0))]
def typedRow484 : LPoly := [(-1,(0,0,0,0,-1,-1)),(-2,(0,0,0,0,-1,0)),(-1,(0,0,0,0,-1,1)),(20,(0,0,0,0,0,-1)),(61,(0,0,0,0,0,0)),(20,(0,0,0,0,0,1)),(3,(0,1,0,0,-1,-1)),(6,(0,1,0,0,-1,0)),(3,(0,1,0,0,-1,1)),(-2,(1,-1,0,-1,0,-1)),(-2,(1,-1,0,-1,0,0)),(4,(1,0,0,-1,0,-1)),(4,(1,0,0,-1,0,0)),(2,(1,1,0,-1,-1,-1)),(2,(1,1,0,-1,-1,0))]
def typedRow485 : LPoly := (typedRow483++typedRow484)
def SixDet22S2_1_2_3_4_5_7_8_9_10Val : UPoly := [(1,typedRow469),(2,typedRow470),(3,typedRow471),(4,typedRow472),(5,typedRow473),(6,typedRow476),(7,typedRow479),(8,typedRow482),(9,typedRow485)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S2_1_2_3_4_5_7_8_9_10 : detFuel 9 SixDet22M [1, 2, 3, 4, 5, 7, 8, 9, 10] 2 = SixDet22S2_1_2_3_4_5_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet22M [2, 3, 4, 5, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 8 SixDet22M [1, 3, 4, 5, 7, 8, 9, 10] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 1, 0)) (detFuel 8 SixDet22M [1, 2, 4, 5, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.off (0, 1, 0, 0, 0, 0)) (detFuel 8 SixDet22M [1, 2, 3, 5, 7, 8, 9, 10] 3))) ([])))) = SixDet22S2_1_2_3_4_5_7_8_9_10Val
  rw [SixDet22S3_2_3_4_5_7_8_9_10, SixDet22S3_1_3_4_5_7_8_9_10, SixDet22S3_1_2_4_5_7_8_9_10, SixDet22S3_1_2_3_5_7_8_9_10]
  all_goals decide +kernel

def typedRow486 : LPoly := [(1,(0,-1,0,0,0,0))]
def typedRow487 : LPoly := [(19,(0,-1,0,0,0,0)),(-1,(0,0,0,0,0,0))]
def typedRow488 : LPoly := [(147,(0,-1,0,0,0,0)),(1,(0,0,0,0,-1,0)),(-16,(0,0,0,0,0,0))]
def typedRow489 : LPoly := [(1,(-1,-1,0,0,0,0)),(-1,(-1,0,0,1,0,0)),(1,(0,-1,0,0,0,-1)),(599,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(14,(0,0,0,0,-1,0)),(-101,(0,0,0,0,0,0)),(1,(1,-1,0,0,0,0)),(-1,(1,0,0,0,0,0))]
def typedRow490 : LPoly := [(11,(-1,-1,0,0,0,0)),(-9,(-1,0,0,1,0,0)),(11,(0,-1,0,0,0,-1)),(1386,(0,-1,0,0,0,0)),(11,(0,-1,0,0,0,1)),(73,(0,0,0,0,-1,0)),(-1,(0,0,0,0,0,-1)),(-321,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(1,(0,0,0,1,0,0)),(11,(1,-1,0,0,0,0)),(1,(1,0,0,-1,-1,0)),(-12,(1,0,0,0,0,0))]
def typedRow491 : LPoly := [(43,(-1,-1,0,0,0,0)),(-1,(-1,-1,0,1,1,0)),(1,(-1,0,0,0,-1,0)),(-29,(-1,0,0,1,0,0)),(-1,(-1,0,0,1,0,1)),(44,(0,-1,0,0,0,-1)),(1826,(0,-1,0,0,0,0)),(44,(0,-1,0,0,0,1)),(1,(0,0,0,0,-1,-1)),(176,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1)),(-8,(0,0,0,0,0,-1)),(-541,(0,0,0,0,0,0)),(-8,(0,0,0,0,0,1)),(7,(0,0,0,1,0,0)),(43,(1,-1,0,0,0,0)),(7,(1,0,0,-1,-1,0)),(1,(1,0,0,0,-1,0)),(-52,(1,0,0,0,0,0))]
def typedRow492 : LPoly := [(1,(-1,-1,0,0,0,-1)),(72,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,0,1)),(-5,(-1,-1,0,1,1,0)),(6,(-1,0,0,0,-1,0)),(-40,(-1,0,0,1,0,0)),(-6,(-1,0,0,1,0,1)),(78,(0,-1,0,0,0,-1)),(1298,(0,-1,0,0,0,0)),(78,(0,-1,0,0,0,1)),(1,(0,-1,0,1,1,0)),(1,(0,0,0,-1,-1,0)),(7,(0,0,0,0,-1,-1)),(196,(0,0,0,0,-1,0)),(7,(0,0,0,0,-1,1)),(-21,(0,0,0,0,0,-1)),(-464,(0,0,0,0,0,0)),(-21,(0,0,0,0,0,1)),(15,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1))]
def typedRow493 : LPoly := [(1,(1,-1,0,0,0,-1)),(72,(1,-1,0,0,0,0)),(1,(1,-1,0,0,0,1)),(1,(1,0,0,-1,-1,-1)),(16,(1,0,0,-1,-1,0)),(6,(1,0,0,0,-1,0)),(-1,(1,0,0,0,0,-1)),(-98,(1,0,0,0,0,0)),(-1,(1,0,0,0,0,1))]
def typedRow494 : LPoly := (typedRow492++typedRow493)
def typedRow495 : LPoly := [(4,(-1,-1,0,0,0,-1)),(48,(-1,-1,0,0,0,0)),(4,(-1,-1,0,0,0,1)),(-7,(-1,-1,0,1,1,0)),(-1,(-1,-1,0,1,1,1)),(9,(-1,0,0,0,-1,0)),(-22,(-1,0,0,1,0,0)),(-10,(-1,0,0,1,0,1)),(59,(0,-1,0,0,0,-1)),(437,(0,-1,0,0,0,0)),(59,(0,-1,0,0,0,1)),(3,(0,-1,0,1,1,0)),(3,(0,0,0,-1,-1,0)),(13,(0,0,0,0,-1,-1)),(86,(0,0,0,0,-1,0)),(13,(0,0,0,0,-1,1)),(-20,(0,0,0,0,0,-1)),(-175,(0,0,0,0,0,0)),(-20,(0,0,0,0,0,1)),(10,(0,0,0,1,0,0))]
def typedRow496 : LPoly := [(4,(0,0,0,1,0,1)),(4,(1,-1,0,0,0,-1)),(48,(1,-1,0,0,0,0)),(4,(1,-1,0,0,0,1)),(4,(1,0,0,-1,-1,-1)),(13,(1,0,0,-1,-1,0)),(9,(1,0,0,0,-1,0)),(-5,(1,0,0,0,0,-1)),(-75,(1,0,0,0,0,0)),(-5,(1,0,0,0,0,1))]
def typedRow497 : LPoly := (typedRow495++typedRow496)
def typedRow498 : LPoly := [(3,(-1,-1,0,0,0,-1)),(9,(-1,-1,0,0,0,0)),(3,(-1,-1,0,0,0,1)),(-2,(-1,-1,0,1,1,0)),(-2,(-1,-1,0,1,1,1)),(1,(-1,0,0,0,-1,-1)),(2,(-1,0,0,0,-1,0)),(1,(-1,0,0,0,-1,1)),(-4,(-1,0,0,1,0,0)),(-4,(-1,0,0,1,0,1)),(15,(0,-1,0,0,0,-1)),(50,(0,-1,0,0,0,0)),(15,(0,-1,0,0,0,1)),(1,(0,-1,0,1,1,0)),(1,(0,-1,0,1,1,1)),(1,(0,0,0,-1,-1,-1)),(1,(0,0,0,-1,-1,0)),(5,(0,0,0,0,-1,-1)),(10,(0,0,0,0,-1,0)),(5,(0,0,0,0,-1,1))]
def typedRow499 : LPoly := [(-5,(0,0,0,0,0,-1)),(-20,(0,0,0,0,0,0)),(-5,(0,0,0,0,0,1)),(2,(0,0,0,1,0,0)),(2,(0,0,0,1,0,1)),(3,(1,-1,0,0,0,-1)),(9,(1,-1,0,0,0,0)),(3,(1,-1,0,0,0,1)),(3,(1,0,0,-1,-1,-1)),(3,(1,0,0,-1,-1,0)),(1,(1,0,0,0,-1,-1)),(2,(1,0,0,0,-1,0)),(1,(1,0,0,0,-1,1)),(-5,(1,0,0,0,0,-1)),(-16,(1,0,0,0,0,0)),(-5,(1,0,0,0,0,1))]
def typedRow500 : LPoly := (typedRow498++typedRow499)
def SixDet22S2_1_2_3_5_6_7_8_9_10Val : UPoly := [(1,typedRow486),(2,typedRow487),(3,typedRow488),(4,typedRow489),(5,typedRow490),(6,typedRow491),(7,typedRow494),(8,typedRow497),(9,typedRow500)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S2_1_2_3_5_6_7_8_9_10 : detFuel 9 SixDet22M [1, 2, 3, 5, 6, 7, 8, 9, 10] 2 = SixDet22S2_1_2_3_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet22M [2, 3, 5, 6, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 8 SixDet22M [1, 3, 5, 6, 7, 8, 9, 10] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 1, 0)) (detFuel 8 SixDet22M [1, 2, 5, 6, 7, 8, 9, 10] 3)) ([]))) = SixDet22S2_1_2_3_5_6_7_8_9_10Val
  rw [SixDet22S3_2_3_5_6_7_8_9_10, SixDet22S3_1_3_5_6_7_8_9_10, SixDet22S3_1_2_5_6_7_8_9_10]
  all_goals decide +kernel

def typedRow501 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow502 : LPoly := [(19,(0,0,0,0,0,0))]
def typedRow503 : LPoly := [(1,(0,-1,0,0,1,0)),(144,(0,0,0,0,0,0)),(1,(0,1,0,0,0,0))]
def typedRow504 : LPoly := [(1,(-1,0,0,0,0,0)),(1,(-1,0,0,1,0,0)),(14,(0,-1,0,0,1,0)),(1,(0,0,0,0,0,-1)),(561,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(-1,(0,0,0,0,1,0)),(13,(0,1,0,0,0,0)),(1,(1,0,0,-1,0,0)),(1,(1,0,0,0,0,0))]
def typedRow505 : LPoly := [(1,(-1,-1,0,1,1,0)),(10,(-1,0,0,0,0,0)),(8,(-1,0,0,1,0,0)),(1,(-1,0,0,1,1,0)),(1,(-1,1,0,1,0,0)),(73,(0,-1,0,0,1,0)),(11,(0,0,0,0,0,-1)),(1206,(0,0,0,0,0,0)),(11,(0,0,0,0,0,1)),(-10,(0,0,0,0,1,0)),(63,(0,1,0,0,0,0)),(8,(1,0,0,-1,0,0)),(10,(1,0,0,0,0,0)),(1,(1,1,0,0,0,0))]
def typedRow506 : LPoly := [(1,(-1,-1,0,0,1,0)),(7,(-1,-1,0,1,1,0)),(33,(-1,0,0,0,0,0)),(23,(-1,0,0,1,0,0)),(1,(-1,0,0,1,0,1)),(6,(-1,0,0,1,1,0)),(6,(-1,1,0,1,0,0)),(1,(0,-1,0,0,1,-1)),(176,(0,-1,0,0,1,0)),(1,(0,-1,0,0,1,1)),(1,(0,0,0,-1,0,0)),(42,(0,0,0,0,0,-1)),(1426,(0,0,0,0,0,0)),(42,(0,0,0,0,0,1)),(-34,(0,0,0,0,1,0)),(1,(0,0,0,1,0,0)),(-1,(0,0,0,1,1,0)),(1,(0,1,0,0,0,-1)),(143,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1))]
def typedRow507 : LPoly := [(-1,(0,1,0,1,0,0)),(1,(1,-1,0,0,1,0)),(1,(1,0,0,-1,0,-1)),(23,(1,0,0,-1,0,0)),(33,(1,0,0,0,0,0)),(-1,(1,0,0,0,1,0)),(9,(1,1,0,0,0,0))]
def typedRow508 : LPoly := (typedRow506++typedRow507)
def typedRow509 : LPoly := [(6,(-1,-1,0,0,1,0)),(16,(-1,-1,0,1,1,0)),(1,(-1,-1,0,1,1,1)),(1,(-1,0,0,0,0,-1)),(42,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1)),(29,(-1,0,0,1,0,0)),(5,(-1,0,0,1,0,1)),(12,(-1,0,0,1,1,0)),(1,(-1,0,0,1,1,1)),(12,(-1,1,0,1,0,0)),(1,(-1,1,0,1,0,1)),(7,(0,-1,0,0,1,-1)),(196,(0,-1,0,0,1,0)),(7,(0,-1,0,0,1,1)),(1,(0,-1,0,1,1,0)),(4,(0,0,0,-1,0,0)),(67,(0,0,0,0,0,-1)),(872,(0,0,0,0,0,0)),(67,(0,0,0,0,0,1))]
def typedRow510 : LPoly := [(-1,(0,0,0,0,1,-1)),(-46,(0,0,0,0,1,0)),(-1,(0,0,0,0,1,1)),(4,(0,0,0,1,0,0)),(-5,(0,0,0,1,1,0)),(5,(0,1,0,0,0,-1)),(154,(0,1,0,0,0,0)),(5,(0,1,0,0,0,1)),(-4,(0,1,0,1,0,0)),(6,(1,-1,0,0,1,0)),(5,(1,0,0,-1,0,-1)),(29,(1,0,0,-1,0,0)),(1,(1,0,0,0,0,-1)),(42,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1)),(-6,(1,0,0,0,1,0)),(26,(1,1,0,0,0,0))]
def typedRow511 : LPoly := (typedRow509++typedRow510)
def typedRow512 : LPoly := [(9,(-1,-1,0,0,1,0)),(13,(-1,-1,0,1,1,0)),(4,(-1,-1,0,1,1,1)),(3,(-1,0,0,0,0,-1)),(18,(-1,0,0,0,0,0)),(3,(-1,0,0,0,0,1)),(16,(-1,0,0,1,0,0)),(7,(-1,0,0,1,0,1)),(9,(-1,0,0,1,1,0)),(3,(-1,0,0,1,1,1)),(9,(-1,1,0,1,0,0)),(3,(-1,1,0,1,0,1)),(13,(0,-1,0,0,1,-1)),(86,(0,-1,0,0,1,0)),(13,(0,-1,0,0,1,1)),(3,(0,-1,0,1,1,0)),(1,(0,0,0,-1,0,-1)),(4,(0,0,0,-1,0,0)),(41,(0,0,0,0,0,-1)),(239,(0,0,0,0,0,0))]
def typedRow513 : LPoly := [(41,(0,0,0,0,0,1)),(-3,(0,0,0,0,1,-1)),(-21,(0,0,0,0,1,0)),(-3,(0,0,0,0,1,1)),(4,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(-7,(0,0,0,1,1,0)),(-1,(0,0,0,1,1,1)),(7,(0,1,0,0,0,-1)),(69,(0,1,0,0,0,0)),(7,(0,1,0,0,0,1)),(-4,(0,1,0,1,0,0)),(-1,(0,1,0,1,0,1)),(9,(1,-1,0,0,1,0)),(7,(1,0,0,-1,0,-1)),(16,(1,0,0,-1,0,0)),(3,(1,0,0,0,0,-1)),(18,(1,0,0,0,0,0)),(3,(1,0,0,0,0,1)),(-9,(1,0,0,0,1,0))]
def typedRow514 : LPoly := [(1,(1,1,0,0,0,-1)),(27,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1))]
def typedRow515 : LPoly := (typedRow512++(typedRow513++typedRow514))
def typedRow516 : LPoly := [(1,(-1,-1,0,0,1,-1)),(2,(-1,-1,0,0,1,0)),(1,(-1,-1,0,0,1,1)),(3,(-1,-1,0,1,1,0)),(3,(-1,-1,0,1,1,1)),(1,(-1,0,0,0,0,-1)),(2,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1)),(3,(-1,0,0,1,0,0)),(3,(-1,0,0,1,0,1)),(2,(-1,0,0,1,1,0)),(2,(-1,0,0,1,1,1)),(2,(-1,1,0,1,0,0)),(2,(-1,1,0,1,0,1)),(5,(0,-1,0,0,1,-1)),(10,(0,-1,0,0,1,0)),(5,(0,-1,0,0,1,1)),(1,(0,-1,0,1,1,0)),(1,(0,-1,0,1,1,1)),(1,(0,0,0,-1,0,-1))]
def typedRow517 : LPoly := [(1,(0,0,0,-1,0,0)),(7,(0,0,0,0,0,-1)),(20,(0,0,0,0,0,0)),(7,(0,0,0,0,0,1)),(-1,(0,0,0,0,1,-1)),(-2,(0,0,0,0,1,0)),(-1,(0,0,0,0,1,1)),(1,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(-2,(0,0,0,1,1,0)),(-2,(0,0,0,1,1,1)),(2,(0,1,0,0,0,-1)),(9,(0,1,0,0,0,0)),(2,(0,1,0,0,0,1)),(-1,(0,1,0,1,0,0)),(-1,(0,1,0,1,0,1)),(1,(1,-1,0,0,1,-1)),(2,(1,-1,0,0,1,0)),(1,(1,-1,0,0,1,1)),(3,(1,0,0,-1,0,-1))]
def typedRow518 : LPoly := [(3,(1,0,0,-1,0,0)),(1,(1,0,0,0,0,-1)),(2,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1)),(-1,(1,0,0,0,1,-1)),(-2,(1,0,0,0,1,0)),(-1,(1,0,0,0,1,1)),(2,(1,1,0,0,0,-1)),(7,(1,1,0,0,0,0)),(2,(1,1,0,0,0,1))]
def typedRow519 : LPoly := (typedRow516++(typedRow517++typedRow518))
def SixDet22S2_1_3_4_5_6_7_8_9_10Val : UPoly := [(1,typedRow501),(2,typedRow502),(3,typedRow503),(4,typedRow504),(5,typedRow505),(6,typedRow508),(7,typedRow511),(8,typedRow515),(9,typedRow519)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S2_1_3_4_5_6_7_8_9_10 : detFuel 9 SixDet22M [1, 3, 4, 5, 6, 7, 8, 9, 10] 2 = SixDet22S2_1_3_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet22M [3, 4, 5, 6, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 1, 0)) (detFuel 8 SixDet22M [1, 4, 5, 6, 7, 8, 9, 10] 3))) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0, 0)) (detFuel 8 SixDet22M [1, 3, 5, 6, 7, 8, 9, 10] 3)) ([]))) = SixDet22S2_1_3_4_5_6_7_8_9_10Val
  rw [SixDet22S3_3_4_5_6_7_8_9_10, SixDet22S3_1_4_5_6_7_8_9_10, SixDet22S3_1_3_5_6_7_8_9_10]
  all_goals decide +kernel

def typedRow520 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow521 : LPoly := [(23,(0,0,0,0,0,0))]
def typedRow522 : LPoly := [(219,(0,0,0,0,0,0))]
def typedRow523 : LPoly := [(1,(-1,0,0,0,0,0)),(1,(-1,0,0,1,0,0)),(1,(0,-1,0,0,1,0)),(1,(0,0,0,0,0,-1)),(1123,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(1,(0,1,0,0,-1,0)),(1,(1,0,0,-1,0,0)),(1,(1,0,0,0,0,0))]
def typedRow524 : LPoly := [(14,(-1,0,0,0,0,0)),(11,(-1,0,0,1,0,0)),(14,(0,-1,0,0,1,0)),(15,(0,0,0,0,0,-1)),(3376,(0,0,0,0,0,0)),(15,(0,0,0,0,0,1)),(14,(0,1,0,0,-1,0)),(11,(1,0,0,-1,0,0)),(14,(1,0,0,0,0,0))]
def typedRow525 : LPoly := [(1,(-1,-1,0,1,1,0)),(73,(-1,0,0,0,0,0)),(46,(-1,0,0,1,0,0)),(1,(-1,0,0,1,0,1)),(73,(0,-1,0,0,1,0)),(1,(0,0,0,-1,0,0)),(85,(0,0,0,0,0,-1)),(6066,(0,0,0,0,0,0)),(85,(0,0,0,0,0,1)),(1,(0,0,0,1,0,0)),(73,(0,1,0,0,-1,0)),(1,(1,0,0,-1,0,-1)),(46,(1,0,0,-1,0,0)),(73,(1,0,0,0,0,0)),(1,(1,1,0,-1,-1,0))]
def typedRow526 : LPoly := [(1,(-1,-1,0,0,1,0)),(7,(-1,-1,0,1,1,0)),(1,(-1,0,0,0,0,-1)),(176,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1)),(91,(-1,0,0,1,0,0)),(8,(-1,0,0,1,0,1)),(1,(-1,1,0,0,-1,0)),(1,(0,-1,0,0,1,-1)),(176,(0,-1,0,0,1,0)),(1,(0,-1,0,0,1,1)),(7,(0,0,0,-1,0,0)),(228,(0,0,0,0,0,-1)),(6363,(0,0,0,0,0,0)),(228,(0,0,0,0,0,1)),(7,(0,0,0,1,0,0)),(1,(0,1,0,0,-1,-1)),(176,(0,1,0,0,-1,0)),(1,(0,1,0,0,-1,1)),(1,(1,-1,0,0,1,0))]
def typedRow527 : LPoly := [(8,(1,0,0,-1,0,-1)),(91,(1,0,0,-1,0,0)),(1,(1,0,0,0,0,-1)),(176,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1)),(7,(1,1,0,-1,-1,0)),(1,(1,1,0,0,-1,0))]
def typedRow528 : LPoly := (typedRow526++typedRow527)
def typedRow529 : LPoly := [(6,(-1,-1,0,0,1,0)),(16,(-1,-1,0,1,1,0)),(1,(-1,-1,0,1,1,1)),(7,(-1,0,0,0,0,-1)),(197,(-1,0,0,0,0,0)),(7,(-1,0,0,0,0,1)),(87,(-1,0,0,1,0,0)),(21,(-1,0,0,1,0,1)),(6,(-1,1,0,0,-1,0)),(7,(0,-1,0,0,1,-1)),(196,(0,-1,0,0,1,0)),(7,(0,-1,0,0,1,1)),(1,(0,-1,0,1,1,0)),(1,(0,0,0,-1,0,-1)),(15,(0,0,0,-1,0,0)),(295,(0,0,0,0,0,-1)),(3642,(0,0,0,0,0,0)),(295,(0,0,0,0,0,1)),(15,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1))]
def typedRow530 : LPoly := [(1,(0,1,0,-1,-1,0)),(7,(0,1,0,0,-1,-1)),(196,(0,1,0,0,-1,0)),(7,(0,1,0,0,-1,1)),(6,(1,-1,0,0,1,0)),(21,(1,0,0,-1,0,-1)),(87,(1,0,0,-1,0,0)),(7,(1,0,0,0,0,-1)),(197,(1,0,0,0,0,0)),(7,(1,0,0,0,0,1)),(1,(1,1,0,-1,-1,-1)),(16,(1,1,0,-1,-1,0)),(6,(1,1,0,0,-1,0))]
def typedRow531 : LPoly := (typedRow529++typedRow530)
def typedRow532 : LPoly := [(9,(-1,-1,0,0,1,0)),(13,(-1,-1,0,1,1,0)),(4,(-1,-1,0,1,1,1)),(13,(-1,0,0,0,0,-1)),(90,(-1,0,0,0,0,0)),(13,(-1,0,0,0,0,1)),(38,(-1,0,0,1,0,0)),(20,(-1,0,0,1,0,1)),(9,(-1,1,0,0,-1,0)),(13,(0,-1,0,0,1,-1)),(86,(0,-1,0,0,1,0)),(13,(0,-1,0,0,1,1)),(3,(0,-1,0,1,1,0)),(4,(0,0,0,-1,0,-1)),(10,(0,0,0,-1,0,0)),(165,(0,0,0,0,0,-1)),(993,(0,0,0,0,0,0)),(165,(0,0,0,0,0,1)),(10,(0,0,0,1,0,0)),(4,(0,0,0,1,0,1))]
def typedRow533 : LPoly := [(3,(0,1,0,-1,-1,0)),(13,(0,1,0,0,-1,-1)),(86,(0,1,0,0,-1,0)),(13,(0,1,0,0,-1,1)),(9,(1,-1,0,0,1,0)),(20,(1,0,0,-1,0,-1)),(38,(1,0,0,-1,0,0)),(13,(1,0,0,0,0,-1)),(90,(1,0,0,0,0,0)),(13,(1,0,0,0,0,1)),(4,(1,1,0,-1,-1,-1)),(13,(1,1,0,-1,-1,0)),(9,(1,1,0,0,-1,0))]
def typedRow534 : LPoly := (typedRow532++typedRow533)
def typedRow535 : LPoly := [(1,(-1,-1,0,0,1,-1)),(2,(-1,-1,0,0,1,0)),(1,(-1,-1,0,0,1,1)),(3,(-1,-1,0,1,1,0)),(3,(-1,-1,0,1,1,1)),(5,(-1,0,0,0,0,-1)),(13,(-1,0,0,0,0,0)),(5,(-1,0,0,0,0,1)),(6,(-1,0,0,1,0,0)),(6,(-1,0,0,1,0,1)),(1,(-1,1,0,0,-1,-1)),(2,(-1,1,0,0,-1,0)),(1,(-1,1,0,0,-1,1)),(5,(0,-1,0,0,1,-1)),(10,(0,-1,0,0,1,0)),(5,(0,-1,0,0,1,1)),(1,(0,-1,0,1,1,0)),(1,(0,-1,0,1,1,1)),(2,(0,0,0,-1,0,-1)),(2,(0,0,0,-1,0,0))]
def typedRow536 : LPoly := [(30,(0,0,0,0,0,-1)),(92,(0,0,0,0,0,0)),(30,(0,0,0,0,0,1)),(2,(0,0,0,1,0,0)),(2,(0,0,0,1,0,1)),(1,(0,1,0,-1,-1,-1)),(1,(0,1,0,-1,-1,0)),(5,(0,1,0,0,-1,-1)),(10,(0,1,0,0,-1,0)),(5,(0,1,0,0,-1,1)),(1,(1,-1,0,0,1,-1)),(2,(1,-1,0,0,1,0)),(1,(1,-1,0,0,1,1)),(6,(1,0,0,-1,0,-1)),(6,(1,0,0,-1,0,0)),(5,(1,0,0,0,0,-1)),(13,(1,0,0,0,0,0)),(5,(1,0,0,0,0,1)),(3,(1,1,0,-1,-1,-1)),(3,(1,1,0,-1,-1,0))]
def typedRow537 : LPoly := [(1,(1,1,0,0,-1,-1)),(2,(1,1,0,0,-1,0)),(1,(1,1,0,0,-1,1))]
def typedRow538 : LPoly := (typedRow535++(typedRow536++typedRow537))
def SixDet22S2_2_3_4_5_6_7_8_9_10Val : UPoly := [(0,typedRow520),(1,typedRow521),(2,typedRow522),(3,typedRow523),(4,typedRow524),(5,typedRow525),(6,typedRow528),(7,typedRow531),(8,typedRow534),(9,typedRow538)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S2_2_3_4_5_6_7_8_9_10 : detFuel 9 SixDet22M [2, 3, 4, 5, 6, 7, 8, 9, 10] 2 = SixDet22S2_2_3_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.diag 3) (detFuel 8 SixDet22M [3, 4, 5, 6, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 1, 0)) (detFuel 8 SixDet22M [2, 4, 5, 6, 7, 8, 9, 10] 3))) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0, 0)) (detFuel 8 SixDet22M [2, 3, 5, 6, 7, 8, 9, 10] 3)) ([]))) = SixDet22S2_2_3_4_5_6_7_8_9_10Val
  rw [SixDet22S3_3_4_5_6_7_8_9_10, SixDet22S3_2_4_5_6_7_8_9_10, SixDet22S3_2_3_5_6_7_8_9_10]
  all_goals decide +kernel

def typedRow539 : LPoly := [(-1,(0,0,-1,0,0,0))]
def typedRow540 : LPoly := [(-23,(0,0,-1,0,0,0)),(1,(0,0,0,0,0,0))]
def typedRow541 : LPoly := [(-219,(0,0,-1,0,0,0)),(19,(0,0,0,0,0,0))]
def typedRow542 : LPoly := [(-1,(-1,0,-1,0,0,0)),(-1,(-1,0,-1,1,0,0)),(-1,(0,-1,-1,0,0,0)),(1,(0,-1,0,0,1,0)),(-1,(0,0,-1,0,0,-1)),(-1124,(0,0,-1,0,0,0)),(-1,(0,0,-1,0,0,1)),(144,(0,0,0,0,0,0)),(-1,(0,1,-1,0,0,0)),(1,(0,1,0,0,0,0)),(-1,(1,0,-1,-1,0,0)),(-1,(1,0,-1,0,0,0))]
def typedRow543 : LPoly := [(-14,(-1,0,-1,0,0,0)),(-11,(-1,0,-1,1,0,0)),(1,(-1,0,0,0,0,0)),(1,(-1,0,0,1,0,0)),(-13,(0,-1,-1,0,0,0)),(14,(0,-1,0,0,1,0)),(-15,(0,0,-1,0,0,-1)),(-3390,(0,0,-1,0,0,0)),(-15,(0,0,-1,0,0,1)),(1,(0,0,0,0,0,-1)),(561,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(-1,(0,0,0,0,1,0)),(-13,(0,1,-1,0,0,0)),(13,(0,1,0,0,0,0)),(-11,(1,0,-1,-1,0,0)),(-14,(1,0,-1,0,0,0)),(1,(1,0,0,-1,0,0)),(1,(1,0,0,0,0,0))]
def typedRow544 : LPoly := [(-1,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,1,1,0)),(-74,(-1,0,-1,0,0,0)),(-46,(-1,0,-1,1,0,0)),(-1,(-1,0,-1,1,0,1)),(10,(-1,0,0,0,0,0)),(8,(-1,0,0,1,0,0)),(1,(-1,0,0,1,1,0)),(-1,(-1,1,-1,1,0,0)),(1,(-1,1,0,1,0,0)),(-63,(0,-1,-1,0,0,0)),(73,(0,-1,0,0,1,0)),(-1,(0,0,-1,-1,0,0)),(-85,(0,0,-1,0,0,-1)),(-6138,(0,0,-1,0,0,0)),(-85,(0,0,-1,0,0,1)),(-1,(0,0,-1,1,0,0)),(11,(0,0,0,0,0,-1)),(1206,(0,0,0,0,0,0)),(11,(0,0,0,0,0,1))]
def typedRow545 : LPoly := [(-10,(0,0,0,0,1,0)),(-63,(0,1,-1,0,0,0)),(63,(0,1,0,0,0,0)),(-1,(1,-1,-1,-1,0,0)),(-1,(1,0,-1,-1,0,-1)),(-46,(1,0,-1,-1,0,0)),(-74,(1,0,-1,0,0,0)),(8,(1,0,0,-1,0,0)),(10,(1,0,0,0,0,0)),(-1,(1,1,-1,0,0,0)),(1,(1,1,0,0,0,0))]
def typedRow546 : LPoly := (typedRow544++typedRow545)
def typedRow547 : LPoly := [(-9,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,0,1,0)),(7,(-1,-1,0,1,1,0)),(-1,(-1,0,-1,0,0,-1)),(-185,(-1,0,-1,0,0,0)),(-1,(-1,0,-1,0,0,1)),(-92,(-1,0,-1,1,0,0)),(-8,(-1,0,-1,1,0,1)),(33,(-1,0,0,0,0,0)),(23,(-1,0,0,1,0,0)),(1,(-1,0,0,1,0,1)),(6,(-1,0,0,1,1,0)),(-6,(-1,1,-1,1,0,0)),(6,(-1,1,0,1,0,0)),(1,(0,-1,-1,-1,0,0)),(-1,(0,-1,-1,0,0,-1)),(-143,(0,-1,-1,0,0,0)),(-1,(0,-1,-1,0,0,1)),(1,(0,-1,0,0,1,-1)),(176,(0,-1,0,0,1,0))]
def typedRow548 : LPoly := [(1,(0,-1,0,0,1,1)),(-7,(0,0,-1,-1,0,0)),(-229,(0,0,-1,0,0,-1)),(-6532,(0,0,-1,0,0,0)),(-229,(0,0,-1,0,0,1)),(-7,(0,0,-1,1,0,0)),(1,(0,0,0,-1,0,0)),(42,(0,0,0,0,0,-1)),(1426,(0,0,0,0,0,0)),(42,(0,0,0,0,0,1)),(-34,(0,0,0,0,1,0)),(1,(0,0,0,1,0,0)),(-1,(0,0,0,1,1,0)),(-1,(0,1,-1,0,0,-1)),(-143,(0,1,-1,0,0,0)),(-1,(0,1,-1,0,0,1)),(1,(0,1,-1,1,0,0)),(1,(0,1,0,0,0,-1)),(143,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1))]
def typedRow549 : LPoly := [(-1,(0,1,0,1,0,0)),(-6,(1,-1,-1,-1,0,0)),(1,(1,-1,0,0,1,0)),(-8,(1,0,-1,-1,0,-1)),(-92,(1,0,-1,-1,0,0)),(-1,(1,0,-1,0,0,-1)),(-185,(1,0,-1,0,0,0)),(-1,(1,0,-1,0,0,1)),(1,(1,0,0,-1,0,-1)),(23,(1,0,0,-1,0,0)),(33,(1,0,0,0,0,0)),(-1,(1,0,0,0,1,0)),(-9,(1,1,-1,0,0,0)),(9,(1,1,0,0,0,0))]
def typedRow550 : LPoly := (typedRow547++(typedRow548++typedRow549))
def typedRow551 : LPoly := [(-26,(-1,-1,-1,0,0,0)),(6,(-1,-1,0,0,1,0)),(16,(-1,-1,0,1,1,0)),(1,(-1,-1,0,1,1,1)),(-7,(-1,0,-1,0,0,-1)),(-223,(-1,0,-1,0,0,0)),(-7,(-1,0,-1,0,0,1)),(-91,(-1,0,-1,1,0,0)),(-21,(-1,0,-1,1,0,1)),(1,(-1,0,0,0,0,-1)),(42,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1)),(29,(-1,0,0,1,0,0)),(5,(-1,0,0,1,0,1)),(12,(-1,0,0,1,1,0)),(1,(-1,0,0,1,1,1)),(-12,(-1,1,-1,1,0,0)),(-1,(-1,1,-1,1,0,1)),(12,(-1,1,0,1,0,0)),(1,(-1,1,0,1,0,1))]
def typedRow552 : LPoly := [(4,(0,-1,-1,-1,0,0)),(-5,(0,-1,-1,0,0,-1)),(-154,(0,-1,-1,0,0,0)),(-5,(0,-1,-1,0,0,1)),(7,(0,-1,0,0,1,-1)),(196,(0,-1,0,0,1,0)),(7,(0,-1,0,0,1,1)),(1,(0,-1,0,1,1,0)),(-1,(0,0,-1,-1,0,-1)),(-16,(0,0,-1,-1,0,0)),(-300,(0,0,-1,0,0,-1)),(-3823,(0,0,-1,0,0,0)),(-300,(0,0,-1,0,0,1)),(-16,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,0,1)),(4,(0,0,0,-1,0,0)),(67,(0,0,0,0,0,-1)),(872,(0,0,0,0,0,0)),(67,(0,0,0,0,0,1)),(-1,(0,0,0,0,1,-1))]
def typedRow553 : LPoly := [(-46,(0,0,0,0,1,0)),(-1,(0,0,0,0,1,1)),(4,(0,0,0,1,0,0)),(-5,(0,0,0,1,1,0)),(-5,(0,1,-1,0,0,-1)),(-154,(0,1,-1,0,0,0)),(-5,(0,1,-1,0,0,1)),(4,(0,1,-1,1,0,0)),(5,(0,1,0,0,0,-1)),(154,(0,1,0,0,0,0)),(5,(0,1,0,0,0,1)),(-4,(0,1,0,1,0,0)),(-1,(1,-1,-1,-1,0,-1)),(-12,(1,-1,-1,-1,0,0)),(6,(1,-1,0,0,1,0)),(-21,(1,0,-1,-1,0,-1)),(-91,(1,0,-1,-1,0,0)),(-7,(1,0,-1,0,0,-1)),(-223,(1,0,-1,0,0,0)),(-7,(1,0,-1,0,0,1))]
def typedRow554 : LPoly := [(5,(1,0,0,-1,0,-1)),(29,(1,0,0,-1,0,0)),(1,(1,0,0,0,0,-1)),(42,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1)),(-6,(1,0,0,0,1,0)),(-26,(1,1,-1,0,0,0)),(26,(1,1,0,0,0,0))]
def typedRow555 : LPoly := ((typedRow551++typedRow552)++(typedRow553++typedRow554))
def typedRow556 : LPoly := [(-1,(-1,-1,-1,0,0,-1)),(-27,(-1,-1,-1,0,0,0)),(-1,(-1,-1,-1,0,0,1)),(9,(-1,-1,0,0,1,0)),(13,(-1,-1,0,1,1,0)),(4,(-1,-1,0,1,1,1)),(-14,(-1,0,-1,0,0,-1)),(-117,(-1,0,-1,0,0,0)),(-14,(-1,0,-1,0,0,1)),(-42,(-1,0,-1,1,0,0)),(-21,(-1,0,-1,1,0,1)),(3,(-1,0,0,0,0,-1)),(18,(-1,0,0,0,0,0)),(3,(-1,0,0,0,0,1)),(16,(-1,0,0,1,0,0)),(7,(-1,0,0,1,0,1)),(9,(-1,0,0,1,1,0)),(3,(-1,0,0,1,1,1)),(-9,(-1,1,-1,1,0,0)),(-3,(-1,1,-1,1,0,1))]
def typedRow557 : LPoly := [(9,(-1,1,0,1,0,0)),(3,(-1,1,0,1,0,1)),(1,(0,-1,-1,-1,0,-1)),(4,(0,-1,-1,-1,0,0)),(-7,(0,-1,-1,0,0,-1)),(-69,(0,-1,-1,0,0,0)),(-7,(0,-1,-1,0,0,1)),(13,(0,-1,0,0,1,-1)),(86,(0,-1,0,0,1,0)),(13,(0,-1,0,0,1,1)),(3,(0,-1,0,1,1,0)),(-4,(0,0,-1,-1,0,-1)),(-13,(0,0,-1,-1,0,0)),(-171,(0,0,-1,0,0,-1)),(-1070,(0,0,-1,0,0,0)),(-171,(0,0,-1,0,0,1)),(-13,(0,0,-1,1,0,0)),(-4,(0,0,-1,1,0,1)),(1,(0,0,0,-1,0,-1)),(4,(0,0,0,-1,0,0))]
def typedRow558 : LPoly := [(41,(0,0,0,0,0,-1)),(239,(0,0,0,0,0,0)),(41,(0,0,0,0,0,1)),(-3,(0,0,0,0,1,-1)),(-21,(0,0,0,0,1,0)),(-3,(0,0,0,0,1,1)),(4,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(-7,(0,0,0,1,1,0)),(-1,(0,0,0,1,1,1)),(-7,(0,1,-1,0,0,-1)),(-69,(0,1,-1,0,0,0)),(-7,(0,1,-1,0,0,1)),(4,(0,1,-1,1,0,0)),(1,(0,1,-1,1,0,1)),(7,(0,1,0,0,0,-1)),(69,(0,1,0,0,0,0)),(7,(0,1,0,0,0,1)),(-4,(0,1,0,1,0,0)),(-1,(0,1,0,1,0,1))]
def typedRow559 : LPoly := [(-3,(1,-1,-1,-1,0,-1)),(-9,(1,-1,-1,-1,0,0)),(9,(1,-1,0,0,1,0)),(-21,(1,0,-1,-1,0,-1)),(-42,(1,0,-1,-1,0,0)),(-14,(1,0,-1,0,0,-1)),(-117,(1,0,-1,0,0,0)),(-14,(1,0,-1,0,0,1)),(7,(1,0,0,-1,0,-1)),(16,(1,0,0,-1,0,0)),(3,(1,0,0,0,0,-1)),(18,(1,0,0,0,0,0)),(3,(1,0,0,0,0,1)),(-9,(1,0,0,0,1,0)),(-1,(1,1,-1,0,0,-1)),(-27,(1,1,-1,0,0,0)),(-1,(1,1,-1,0,0,1)),(1,(1,1,0,0,0,-1)),(27,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1))]
def typedRow560 : LPoly := ((typedRow556++typedRow557)++(typedRow558++typedRow559))
def typedRow561 : LPoly := [(-2,(-1,-1,-1,0,0,-1)),(-7,(-1,-1,-1,0,0,0)),(-2,(-1,-1,-1,0,0,1)),(1,(-1,-1,0,0,1,-1)),(2,(-1,-1,0,0,1,0)),(1,(-1,-1,0,0,1,1)),(3,(-1,-1,0,1,1,0)),(3,(-1,-1,0,1,1,1)),(-7,(-1,0,-1,0,0,-1)),(-20,(-1,0,-1,0,0,0)),(-7,(-1,0,-1,0,0,1)),(-7,(-1,0,-1,1,0,0)),(-7,(-1,0,-1,1,0,1)),(1,(-1,0,0,0,0,-1)),(2,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1)),(3,(-1,0,0,1,0,0)),(3,(-1,0,0,1,0,1)),(2,(-1,0,0,1,1,0)),(2,(-1,0,0,1,1,1))]
def typedRow562 : LPoly := [(-2,(-1,1,-1,1,0,0)),(-2,(-1,1,-1,1,0,1)),(2,(-1,1,0,1,0,0)),(2,(-1,1,0,1,0,1)),(1,(0,-1,-1,-1,0,-1)),(1,(0,-1,-1,-1,0,0)),(-2,(0,-1,-1,0,0,-1)),(-9,(0,-1,-1,0,0,0)),(-2,(0,-1,-1,0,0,1)),(5,(0,-1,0,0,1,-1)),(10,(0,-1,0,0,1,0)),(5,(0,-1,0,0,1,1)),(1,(0,-1,0,1,1,0)),(1,(0,-1,0,1,1,1)),(-3,(0,0,-1,-1,0,-1)),(-3,(0,0,-1,-1,0,0)),(-30,(0,0,-1,0,0,-1)),(-102,(0,0,-1,0,0,0)),(-30,(0,0,-1,0,0,1)),(-3,(0,0,-1,1,0,0))]
def typedRow563 : LPoly := [(-3,(0,0,-1,1,0,1)),(1,(0,0,0,-1,0,-1)),(1,(0,0,0,-1,0,0)),(7,(0,0,0,0,0,-1)),(20,(0,0,0,0,0,0)),(7,(0,0,0,0,0,1)),(-1,(0,0,0,0,1,-1)),(-2,(0,0,0,0,1,0)),(-1,(0,0,0,0,1,1)),(1,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(-2,(0,0,0,1,1,0)),(-2,(0,0,0,1,1,1)),(-2,(0,1,-1,0,0,-1)),(-9,(0,1,-1,0,0,0)),(-2,(0,1,-1,0,0,1)),(1,(0,1,-1,1,0,0)),(1,(0,1,-1,1,0,1)),(2,(0,1,0,0,0,-1)),(9,(0,1,0,0,0,0))]
def typedRow564 : LPoly := [(2,(0,1,0,0,0,1)),(-1,(0,1,0,1,0,0)),(-1,(0,1,0,1,0,1)),(-2,(1,-1,-1,-1,0,-1)),(-2,(1,-1,-1,-1,0,0)),(1,(1,-1,0,0,1,-1)),(2,(1,-1,0,0,1,0)),(1,(1,-1,0,0,1,1)),(-7,(1,0,-1,-1,0,-1)),(-7,(1,0,-1,-1,0,0)),(-7,(1,0,-1,0,0,-1)),(-20,(1,0,-1,0,0,0)),(-7,(1,0,-1,0,0,1)),(3,(1,0,0,-1,0,-1)),(3,(1,0,0,-1,0,0)),(1,(1,0,0,0,0,-1)),(2,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1)),(-1,(1,0,0,0,1,-1)),(-2,(1,0,0,0,1,0))]
def typedRow565 : LPoly := [(-1,(1,0,0,0,1,1)),(-2,(1,1,-1,0,0,-1)),(-7,(1,1,-1,0,0,0)),(-2,(1,1,-1,0,0,1)),(2,(1,1,0,0,0,-1)),(7,(1,1,0,0,0,0)),(2,(1,1,0,0,0,1))]
def typedRow566 : LPoly := ((typedRow561++typedRow562)++(typedRow563++(typedRow564++typedRow565)))
def SixDet22S1_0_1_3_4_5_6_7_8_9_10Val : UPoly := [(1,typedRow539),(2,typedRow540),(3,typedRow541),(4,typedRow542),(5,typedRow543),(6,typedRow546),(7,typedRow550),(8,typedRow555),(9,typedRow560),(10,typedRow566)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S1_0_1_3_4_5_6_7_8_9_10 : detFuel 10 SixDet22M [0, 1, 3, 4, 5, 6, 7, 8, 9, 10] 1 = SixDet22S1_0_1_3_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 9 SixDet22M [1, 3, 4, 5, 6, 7, 8, 9, 10] 2)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 9 SixDet22M [0, 3, 4, 5, 6, 7, 8, 9, 10] 2))) (addUP (negUP (mulEntry (Entry.off (0, 1, 0, 0, 0, 0)) (detFuel 9 SixDet22M [0, 1, 3, 5, 6, 7, 8, 9, 10] 2))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 9 SixDet22M [0, 1, 3, 4, 5, 7, 8, 9, 10] 2))) ([])))) = SixDet22S1_0_1_3_4_5_6_7_8_9_10Val
  rw [SixDet22S2_1_3_4_5_6_7_8_9_10, SixDet22S2_0_3_4_5_6_7_8_9_10, SixDet22S2_0_1_3_5_6_7_8_9_10, SixDet22S2_0_1_3_4_5_7_8_9_10]
  all_goals decide +kernel

def typedRow567 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow568 : LPoly := [(-1,(0,0,-1,0,0,0)),(23,(0,0,0,0,0,0))]
def typedRow569 : LPoly := [(-19,(0,0,-1,0,0,0)),(219,(0,0,0,0,0,0))]
def typedRow570 : LPoly := [(1,(-1,0,0,0,0,0)),(1,(-1,0,0,1,0,0)),(-1,(0,-1,-1,0,0,0)),(1,(0,-1,0,0,1,0)),(-144,(0,0,-1,0,0,0)),(1,(0,0,0,0,0,-1)),(1123,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(-1,(0,1,-1,0,-1,0)),(1,(0,1,0,0,-1,0)),(1,(1,0,0,-1,0,0)),(1,(1,0,0,0,0,0))]
def typedRow571 : LPoly := [(-1,(-1,0,-1,0,0,0)),(-1,(-1,0,-1,1,0,0)),(14,(-1,0,0,0,0,0)),(11,(-1,0,0,1,0,0)),(-13,(0,-1,-1,0,0,0)),(14,(0,-1,0,0,1,0)),(1,(0,0,-1,0,-1,0)),(-1,(0,0,-1,0,0,-1)),(-561,(0,0,-1,0,0,0)),(-1,(0,0,-1,0,0,1)),(15,(0,0,0,0,0,-1)),(3376,(0,0,0,0,0,0)),(15,(0,0,0,0,0,1)),(-14,(0,1,-1,0,-1,0)),(14,(0,1,0,0,-1,0)),(-1,(1,0,-1,-1,0,0)),(-1,(1,0,-1,0,0,0)),(11,(1,0,0,-1,0,0)),(14,(1,0,0,0,0,0))]
def typedRow572 : LPoly := [(-1,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,1,1,0)),(-10,(-1,0,-1,0,0,0)),(-8,(-1,0,-1,1,0,0)),(73,(-1,0,0,0,0,0)),(46,(-1,0,0,1,0,0)),(1,(-1,0,0,1,0,1)),(-63,(0,-1,-1,0,0,0)),(73,(0,-1,0,0,1,0)),(10,(0,0,-1,0,-1,0)),(-11,(0,0,-1,0,0,-1)),(-1206,(0,0,-1,0,0,0)),(-11,(0,0,-1,0,0,1)),(1,(0,0,0,-1,0,0)),(85,(0,0,0,0,0,-1)),(6066,(0,0,0,0,0,0)),(85,(0,0,0,0,0,1)),(1,(0,0,0,1,0,0)),(-73,(0,1,-1,0,-1,0)),(73,(0,1,0,0,-1,0))]
def typedRow573 : LPoly := [(-1,(1,-1,-1,-1,0,0)),(-1,(1,0,-1,-1,-1,0)),(-8,(1,0,-1,-1,0,0)),(-10,(1,0,-1,0,0,0)),(1,(1,0,0,-1,0,-1)),(46,(1,0,0,-1,0,0)),(73,(1,0,0,0,0,0)),(-1,(1,1,-1,-1,-1,0)),(1,(1,1,0,-1,-1,0))]
def typedRow574 : LPoly := (typedRow572++typedRow573)
def typedRow575 : LPoly := [(-9,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,0,1,0)),(7,(-1,-1,0,1,1,0)),(1,(-1,0,-1,0,-1,0)),(-33,(-1,0,-1,0,0,0)),(-23,(-1,0,-1,1,0,0)),(-1,(-1,0,-1,1,0,1)),(1,(-1,0,0,0,0,-1)),(176,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1)),(91,(-1,0,0,1,0,0)),(8,(-1,0,0,1,0,1)),(-1,(-1,1,-1,0,-1,0)),(1,(-1,1,0,0,-1,0)),(1,(0,-1,-1,-1,0,0)),(-1,(0,-1,-1,0,0,-1)),(-143,(0,-1,-1,0,0,0)),(-1,(0,-1,-1,0,0,1)),(1,(0,-1,0,0,1,-1)),(176,(0,-1,0,0,1,0))]
def typedRow576 : LPoly := [(1,(0,-1,0,0,1,1)),(1,(0,0,-1,-1,-1,0)),(-1,(0,0,-1,-1,0,0)),(34,(0,0,-1,0,-1,0)),(-42,(0,0,-1,0,0,-1)),(-1426,(0,0,-1,0,0,0)),(-42,(0,0,-1,0,0,1)),(-1,(0,0,-1,1,0,0)),(7,(0,0,0,-1,0,0)),(228,(0,0,0,0,0,-1)),(6363,(0,0,0,0,0,0)),(228,(0,0,0,0,0,1)),(7,(0,0,0,1,0,0)),(-1,(0,1,-1,0,-1,-1)),(-176,(0,1,-1,0,-1,0)),(-1,(0,1,-1,0,-1,1)),(1,(0,1,0,0,-1,-1)),(176,(0,1,0,0,-1,0)),(1,(0,1,0,0,-1,1)),(-6,(1,-1,-1,-1,0,0))]
def typedRow577 : LPoly := [(1,(1,-1,0,0,1,0)),(-6,(1,0,-1,-1,-1,0)),(-1,(1,0,-1,-1,0,-1)),(-23,(1,0,-1,-1,0,0)),(-33,(1,0,-1,0,0,0)),(8,(1,0,0,-1,0,-1)),(91,(1,0,0,-1,0,0)),(1,(1,0,0,0,0,-1)),(176,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1)),(-7,(1,1,-1,-1,-1,0)),(-1,(1,1,-1,0,-1,0)),(7,(1,1,0,-1,-1,0)),(1,(1,1,0,0,-1,0))]
def typedRow578 : LPoly := (typedRow575++(typedRow576++typedRow577))
def typedRow579 : LPoly := [(-26,(-1,-1,-1,0,0,0)),(6,(-1,-1,0,0,1,0)),(16,(-1,-1,0,1,1,0)),(1,(-1,-1,0,1,1,1)),(6,(-1,0,-1,0,-1,0)),(-1,(-1,0,-1,0,0,-1)),(-42,(-1,0,-1,0,0,0)),(-1,(-1,0,-1,0,0,1)),(-29,(-1,0,-1,1,0,0)),(-5,(-1,0,-1,1,0,1)),(7,(-1,0,0,0,0,-1)),(197,(-1,0,0,0,0,0)),(7,(-1,0,0,0,0,1)),(87,(-1,0,0,1,0,0)),(21,(-1,0,0,1,0,1)),(-6,(-1,1,-1,0,-1,0)),(6,(-1,1,0,0,-1,0)),(4,(0,-1,-1,-1,0,0)),(-5,(0,-1,-1,0,0,-1)),(-154,(0,-1,-1,0,0,0))]
def typedRow580 : LPoly := [(-5,(0,-1,-1,0,0,1)),(7,(0,-1,0,0,1,-1)),(196,(0,-1,0,0,1,0)),(7,(0,-1,0,0,1,1)),(1,(0,-1,0,1,1,0)),(5,(0,0,-1,-1,-1,0)),(-4,(0,0,-1,-1,0,0)),(1,(0,0,-1,0,-1,-1)),(46,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,-1,1)),(-67,(0,0,-1,0,0,-1)),(-872,(0,0,-1,0,0,0)),(-67,(0,0,-1,0,0,1)),(-4,(0,0,-1,1,0,0)),(1,(0,0,0,-1,0,-1)),(15,(0,0,0,-1,0,0)),(295,(0,0,0,0,0,-1)),(3642,(0,0,0,0,0,0)),(295,(0,0,0,0,0,1)),(15,(0,0,0,1,0,0))]
def typedRow581 : LPoly := [(1,(0,0,0,1,0,1)),(-1,(0,1,-1,-1,-1,0)),(-7,(0,1,-1,0,-1,-1)),(-196,(0,1,-1,0,-1,0)),(-7,(0,1,-1,0,-1,1)),(1,(0,1,0,-1,-1,0)),(7,(0,1,0,0,-1,-1)),(196,(0,1,0,0,-1,0)),(7,(0,1,0,0,-1,1)),(-1,(1,-1,-1,-1,0,-1)),(-12,(1,-1,-1,-1,0,0)),(6,(1,-1,0,0,1,0)),(-1,(1,0,-1,-1,-1,-1)),(-12,(1,0,-1,-1,-1,0)),(-5,(1,0,-1,-1,0,-1)),(-29,(1,0,-1,-1,0,0)),(-1,(1,0,-1,0,0,-1)),(-42,(1,0,-1,0,0,0)),(-1,(1,0,-1,0,0,1)),(21,(1,0,0,-1,0,-1))]
def typedRow582 : LPoly := [(87,(1,0,0,-1,0,0)),(7,(1,0,0,0,0,-1)),(197,(1,0,0,0,0,0)),(7,(1,0,0,0,0,1)),(-1,(1,1,-1,-1,-1,-1)),(-16,(1,1,-1,-1,-1,0)),(-6,(1,1,-1,0,-1,0)),(1,(1,1,0,-1,-1,-1)),(16,(1,1,0,-1,-1,0)),(6,(1,1,0,0,-1,0))]
def typedRow583 : LPoly := ((typedRow579++typedRow580)++(typedRow581++typedRow582))
def typedRow584 : LPoly := [(-1,(-1,-1,-1,0,0,-1)),(-27,(-1,-1,-1,0,0,0)),(-1,(-1,-1,-1,0,0,1)),(9,(-1,-1,0,0,1,0)),(13,(-1,-1,0,1,1,0)),(4,(-1,-1,0,1,1,1)),(9,(-1,0,-1,0,-1,0)),(-3,(-1,0,-1,0,0,-1)),(-18,(-1,0,-1,0,0,0)),(-3,(-1,0,-1,0,0,1)),(-16,(-1,0,-1,1,0,0)),(-7,(-1,0,-1,1,0,1)),(13,(-1,0,0,0,0,-1)),(90,(-1,0,0,0,0,0)),(13,(-1,0,0,0,0,1)),(38,(-1,0,0,1,0,0)),(20,(-1,0,0,1,0,1)),(-9,(-1,1,-1,0,-1,0)),(9,(-1,1,0,0,-1,0)),(1,(0,-1,-1,-1,0,-1))]
def typedRow585 : LPoly := [(4,(0,-1,-1,-1,0,0)),(-7,(0,-1,-1,0,0,-1)),(-69,(0,-1,-1,0,0,0)),(-7,(0,-1,-1,0,0,1)),(13,(0,-1,0,0,1,-1)),(86,(0,-1,0,0,1,0)),(13,(0,-1,0,0,1,1)),(3,(0,-1,0,1,1,0)),(1,(0,0,-1,-1,-1,-1)),(7,(0,0,-1,-1,-1,0)),(-1,(0,0,-1,-1,0,-1)),(-4,(0,0,-1,-1,0,0)),(3,(0,0,-1,0,-1,-1)),(21,(0,0,-1,0,-1,0)),(3,(0,0,-1,0,-1,1)),(-41,(0,0,-1,0,0,-1)),(-239,(0,0,-1,0,0,0)),(-41,(0,0,-1,0,0,1)),(-4,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,0,1))]
def typedRow586 : LPoly := [(4,(0,0,0,-1,0,-1)),(10,(0,0,0,-1,0,0)),(165,(0,0,0,0,0,-1)),(993,(0,0,0,0,0,0)),(165,(0,0,0,0,0,1)),(10,(0,0,0,1,0,0)),(4,(0,0,0,1,0,1)),(-3,(0,1,-1,-1,-1,0)),(-13,(0,1,-1,0,-1,-1)),(-86,(0,1,-1,0,-1,0)),(-13,(0,1,-1,0,-1,1)),(3,(0,1,0,-1,-1,0)),(13,(0,1,0,0,-1,-1)),(86,(0,1,0,0,-1,0)),(13,(0,1,0,0,-1,1)),(-3,(1,-1,-1,-1,0,-1)),(-9,(1,-1,-1,-1,0,0)),(9,(1,-1,0,0,1,0)),(-3,(1,0,-1,-1,-1,-1)),(-9,(1,0,-1,-1,-1,0))]
def typedRow587 : LPoly := [(-7,(1,0,-1,-1,0,-1)),(-16,(1,0,-1,-1,0,0)),(-3,(1,0,-1,0,0,-1)),(-18,(1,0,-1,0,0,0)),(-3,(1,0,-1,0,0,1)),(20,(1,0,0,-1,0,-1)),(38,(1,0,0,-1,0,0)),(13,(1,0,0,0,0,-1)),(90,(1,0,0,0,0,0)),(13,(1,0,0,0,0,1)),(-4,(1,1,-1,-1,-1,-1)),(-13,(1,1,-1,-1,-1,0)),(-9,(1,1,-1,0,-1,0)),(4,(1,1,0,-1,-1,-1)),(13,(1,1,0,-1,-1,0)),(9,(1,1,0,0,-1,0))]
def typedRow588 : LPoly := ((typedRow584++typedRow585)++(typedRow586++typedRow587))
def typedRow589 : LPoly := [(-2,(-1,-1,-1,0,0,-1)),(-7,(-1,-1,-1,0,0,0)),(-2,(-1,-1,-1,0,0,1)),(1,(-1,-1,0,0,1,-1)),(2,(-1,-1,0,0,1,0)),(1,(-1,-1,0,0,1,1)),(3,(-1,-1,0,1,1,0)),(3,(-1,-1,0,1,1,1)),(1,(-1,0,-1,0,-1,-1)),(2,(-1,0,-1,0,-1,0)),(1,(-1,0,-1,0,-1,1)),(-1,(-1,0,-1,0,0,-1)),(-2,(-1,0,-1,0,0,0)),(-1,(-1,0,-1,0,0,1)),(-3,(-1,0,-1,1,0,0)),(-3,(-1,0,-1,1,0,1)),(5,(-1,0,0,0,0,-1)),(13,(-1,0,0,0,0,0)),(5,(-1,0,0,0,0,1)),(6,(-1,0,0,1,0,0))]
def typedRow590 : LPoly := [(6,(-1,0,0,1,0,1)),(-1,(-1,1,-1,0,-1,-1)),(-2,(-1,1,-1,0,-1,0)),(-1,(-1,1,-1,0,-1,1)),(1,(-1,1,0,0,-1,-1)),(2,(-1,1,0,0,-1,0)),(1,(-1,1,0,0,-1,1)),(1,(0,-1,-1,-1,0,-1)),(1,(0,-1,-1,-1,0,0)),(-2,(0,-1,-1,0,0,-1)),(-9,(0,-1,-1,0,0,0)),(-2,(0,-1,-1,0,0,1)),(5,(0,-1,0,0,1,-1)),(10,(0,-1,0,0,1,0)),(5,(0,-1,0,0,1,1)),(1,(0,-1,0,1,1,0)),(1,(0,-1,0,1,1,1)),(2,(0,0,-1,-1,-1,-1)),(2,(0,0,-1,-1,-1,0)),(-1,(0,0,-1,-1,0,-1))]
def typedRow591 : LPoly := [(-1,(0,0,-1,-1,0,0)),(1,(0,0,-1,0,-1,-1)),(2,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,-1,1)),(-7,(0,0,-1,0,0,-1)),(-20,(0,0,-1,0,0,0)),(-7,(0,0,-1,0,0,1)),(-1,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,0,1)),(2,(0,0,0,-1,0,-1)),(2,(0,0,0,-1,0,0)),(30,(0,0,0,0,0,-1)),(92,(0,0,0,0,0,0)),(30,(0,0,0,0,0,1)),(2,(0,0,0,1,0,0)),(2,(0,0,0,1,0,1)),(-1,(0,1,-1,-1,-1,-1)),(-1,(0,1,-1,-1,-1,0)),(-5,(0,1,-1,0,-1,-1)),(-10,(0,1,-1,0,-1,0))]
def typedRow592 : LPoly := [(-5,(0,1,-1,0,-1,1)),(1,(0,1,0,-1,-1,-1)),(1,(0,1,0,-1,-1,0)),(5,(0,1,0,0,-1,-1)),(10,(0,1,0,0,-1,0)),(5,(0,1,0,0,-1,1)),(-2,(1,-1,-1,-1,0,-1)),(-2,(1,-1,-1,-1,0,0)),(1,(1,-1,0,0,1,-1)),(2,(1,-1,0,0,1,0)),(1,(1,-1,0,0,1,1)),(-2,(1,0,-1,-1,-1,-1)),(-2,(1,0,-1,-1,-1,0)),(-3,(1,0,-1,-1,0,-1)),(-3,(1,0,-1,-1,0,0)),(-1,(1,0,-1,0,0,-1)),(-2,(1,0,-1,0,0,0)),(-1,(1,0,-1,0,0,1)),(6,(1,0,0,-1,0,-1)),(6,(1,0,0,-1,0,0))]
def typedRow593 : LPoly := [(5,(1,0,0,0,0,-1)),(13,(1,0,0,0,0,0)),(5,(1,0,0,0,0,1)),(-3,(1,1,-1,-1,-1,-1)),(-3,(1,1,-1,-1,-1,0)),(-1,(1,1,-1,0,-1,-1)),(-2,(1,1,-1,0,-1,0)),(-1,(1,1,-1,0,-1,1)),(3,(1,1,0,-1,-1,-1)),(3,(1,1,0,-1,-1,0)),(1,(1,1,0,0,-1,-1)),(2,(1,1,0,0,-1,0)),(1,(1,1,0,0,-1,1))]
def typedRow594 : LPoly := ((typedRow589++typedRow590)++(typedRow591++(typedRow592++typedRow593)))
def SixDet22S1_0_2_3_4_5_6_7_8_9_10Val : UPoly := [(1,typedRow567),(2,typedRow568),(3,typedRow569),(4,typedRow570),(5,typedRow571),(6,typedRow574),(7,typedRow578),(8,typedRow583),(9,typedRow588),(10,typedRow594)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S1_0_2_3_4_5_6_7_8_9_10 : detFuel 10 SixDet22M [0, 2, 3, 4, 5, 6, 7, 8, 9, 10] 1 = SixDet22S1_0_2_3_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 9 SixDet22M [2, 3, 4, 5, 6, 7, 8, 9, 10] 2)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 9 SixDet22M [0, 3, 4, 5, 6, 7, 8, 9, 10] 2))) (addUP (negUP (mulEntry (Entry.off (0, 1, 0, 0, 0, 0)) (detFuel 9 SixDet22M [0, 2, 3, 5, 6, 7, 8, 9, 10] 2))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 9 SixDet22M [0, 2, 3, 4, 5, 7, 8, 9, 10] 2))) ([])))) = SixDet22S1_0_2_3_4_5_6_7_8_9_10Val
  rw [SixDet22S2_2_3_4_5_6_7_8_9_10, SixDet22S2_0_3_4_5_6_7_8_9_10, SixDet22S2_0_2_3_5_6_7_8_9_10, SixDet22S2_0_2_3_4_5_7_8_9_10]
  all_goals decide +kernel

def typedRow595 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow596 : LPoly := [(26,(0,0,0,0,0,0))]
def typedRow597 : LPoly := [(285,(0,0,0,0,0,0))]
def typedRow598 : LPoly := [(1,(-1,0,0,0,0,0)),(1,(-1,0,0,1,0,0)),(1,(0,-1,0,0,0,0)),(1,(0,-1,0,0,1,0)),(1,(0,0,0,0,0,-1)),(1722,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(1,(0,1,0,0,-1,0)),(1,(0,1,0,0,0,0)),(1,(1,0,0,-1,0,0)),(1,(1,0,0,0,0,0))]
def typedRow599 : LPoly := [(17,(-1,0,0,0,0,0)),(14,(-1,0,0,1,0,0)),(15,(0,-1,0,0,0,0)),(16,(0,-1,0,0,1,0)),(18,(0,0,0,0,0,-1)),(6292,(0,0,0,0,0,0)),(18,(0,0,0,0,0,1)),(16,(0,1,0,0,-1,0)),(15,(0,1,0,0,0,0)),(14,(1,0,0,-1,0,0)),(17,(1,0,0,0,0,0))]
def typedRow600 : LPoly := [(1,(-1,-1,0,0,0,0)),(1,(-1,-1,0,1,1,0)),(113,(-1,0,0,0,0,0)),(77,(-1,0,0,1,0,0)),(1,(-1,0,0,1,0,1)),(1,(-1,1,0,1,0,0)),(88,(0,-1,0,0,0,0)),(100,(0,-1,0,0,1,0)),(1,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,0)),(127,(0,0,0,0,0,-1)),(14347,(0,0,0,0,0,0)),(127,(0,0,0,0,0,1)),(1,(0,0,0,0,1,0)),(1,(0,0,0,1,0,0)),(100,(0,1,0,0,-1,0)),(88,(0,1,0,0,0,0)),(1,(1,-1,0,-1,0,0)),(1,(1,0,0,-1,0,-1)),(77,(1,0,0,-1,0,0))]
def typedRow601 : LPoly := [(113,(1,0,0,0,0,0)),(1,(1,1,0,-1,-1,0)),(1,(1,1,0,0,0,0))]
def typedRow602 : LPoly := (typedRow600++typedRow601)
def typedRow603 : LPoly := [(11,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,1,0)),(9,(-1,-1,0,1,1,0)),(1,(-1,0,0,0,0,-1)),(374,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1)),(212,(-1,0,0,1,0,0)),(11,(-1,0,0,1,0,1)),(-1,(-1,0,0,1,1,0)),(1,(-1,1,0,0,-1,0)),(8,(-1,1,0,1,0,0)),(-1,(0,-1,0,-1,0,0)),(1,(0,-1,0,0,0,-1)),(258,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(1,(0,-1,0,0,1,-1)),(311,(0,-1,0,0,1,0)),(1,(0,-1,0,0,1,1)),(10,(0,0,0,-1,0,0)),(10,(0,0,0,0,-1,0))]
def typedRow604 : LPoly := [(449,(0,0,0,0,0,-1)),(20325,(0,0,0,0,0,0)),(449,(0,0,0,0,0,1)),(10,(0,0,0,0,1,0)),(10,(0,0,0,1,0,0)),(1,(0,1,0,0,-1,-1)),(311,(0,1,0,0,-1,0)),(1,(0,1,0,0,-1,1)),(1,(0,1,0,0,0,-1)),(258,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(-1,(0,1,0,1,0,0)),(8,(1,-1,0,-1,0,0)),(1,(1,-1,0,0,1,0)),(-1,(1,0,0,-1,-1,0)),(11,(1,0,0,-1,0,-1)),(212,(1,0,0,-1,0,0)),(1,(1,0,0,0,0,-1)),(374,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1))]
def typedRow605 : LPoly := [(9,(1,1,0,-1,-1,0)),(1,(1,1,0,0,-1,0)),(11,(1,1,0,0,0,0))]
def typedRow606 : LPoly := (typedRow603++(typedRow604++typedRow605))
def typedRow607 : LPoly := [(43,(-1,-1,0,0,0,0)),(8,(-1,-1,0,0,1,0)),(29,(-1,-1,0,1,1,0)),(1,(-1,-1,0,1,1,1)),(1,(-1,0,0,0,-1,0)),(10,(-1,0,0,0,0,-1)),(649,(-1,0,0,0,0,0)),(10,(-1,0,0,0,0,1)),(308,(-1,0,0,1,0,0)),(43,(-1,0,0,1,0,1)),(-5,(-1,0,0,1,1,0)),(8,(-1,1,0,0,-1,0)),(23,(-1,1,0,1,0,0)),(1,(-1,1,0,1,0,1)),(-6,(0,-1,0,-1,0,0)),(7,(0,-1,0,0,0,-1)),(398,(0,-1,0,0,0,0)),(7,(0,-1,0,0,0,1)),(9,(0,-1,0,0,1,-1)),(506,(0,-1,0,0,1,0))]
def typedRow608 : LPoly := [(9,(0,-1,0,0,1,1)),(1,(0,-1,0,1,1,0)),(1,(0,0,0,-1,-1,0)),(1,(0,0,0,-1,0,-1)),(35,(0,0,0,-1,0,0)),(34,(0,0,0,0,-1,0)),(841,(0,0,0,0,0,-1)),(17254,(0,0,0,0,0,0)),(841,(0,0,0,0,0,1)),(34,(0,0,0,0,1,0)),(35,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(1,(0,0,0,1,1,0)),(1,(0,1,0,-1,-1,0)),(9,(0,1,0,0,-1,-1)),(506,(0,1,0,0,-1,0)),(9,(0,1,0,0,-1,1)),(7,(0,1,0,0,0,-1)),(398,(0,1,0,0,0,0)),(7,(0,1,0,0,0,1))]
def typedRow609 : LPoly := [(-6,(0,1,0,1,0,0)),(1,(1,-1,0,-1,0,-1)),(23,(1,-1,0,-1,0,0)),(8,(1,-1,0,0,1,0)),(-5,(1,0,0,-1,-1,0)),(43,(1,0,0,-1,0,-1)),(308,(1,0,0,-1,0,0)),(10,(1,0,0,0,0,-1)),(649,(1,0,0,0,0,0)),(10,(1,0,0,0,0,1)),(1,(1,0,0,0,1,0)),(1,(1,1,0,-1,-1,-1)),(29,(1,1,0,-1,-1,0)),(8,(1,1,0,0,-1,0)),(43,(1,1,0,0,0,0))]
def typedRow610 : LPoly := (typedRow607++(typedRow608++typedRow609))
def typedRow611 : LPoly := [(1,(-1,-1,0,0,0,-1)),(72,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,0,1)),(21,(-1,-1,0,0,1,0)),(40,(-1,-1,0,1,1,0)),(6,(-1,-1,0,1,1,1)),(6,(-1,0,0,0,-1,0)),(32,(-1,0,0,0,0,-1)),(567,(-1,0,0,0,0,0)),(32,(-1,0,0,0,0,1)),(230,(-1,0,0,1,0,0)),(72,(-1,0,0,1,0,1)),(-7,(-1,0,0,1,1,0)),(-1,(-1,0,0,1,1,1)),(21,(-1,1,0,0,-1,0)),(28,(-1,1,0,1,0,0)),(5,(-1,1,0,1,0,1)),(-1,(0,-1,0,-1,0,-1)),(-11,(0,-1,0,-1,0,0)),(16,(0,-1,0,0,0,-1))]
def typedRow612 : LPoly := [(310,(0,-1,0,0,0,0)),(16,(0,-1,0,0,0,1)),(26,(0,-1,0,0,1,-1)),(411,(0,-1,0,0,1,0)),(26,(0,-1,0,0,1,1)),(5,(0,-1,0,1,1,0)),(4,(0,0,0,-1,-1,0)),(7,(0,0,0,-1,0,-1)),(51,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,-1)),(46,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1)),(806,(0,0,0,0,0,-1)),(8138,(0,0,0,0,0,0)),(806,(0,0,0,0,0,1)),(1,(0,0,0,0,1,-1)),(46,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(51,(0,0,0,1,0,0)),(7,(0,0,0,1,0,1))]
def typedRow613 : LPoly := [(4,(0,0,0,1,1,0)),(5,(0,1,0,-1,-1,0)),(26,(0,1,0,0,-1,-1)),(411,(0,1,0,0,-1,0)),(26,(0,1,0,0,-1,1)),(16,(0,1,0,0,0,-1)),(310,(0,1,0,0,0,0)),(16,(0,1,0,0,0,1)),(-11,(0,1,0,1,0,0)),(-1,(0,1,0,1,0,1)),(5,(1,-1,0,-1,0,-1)),(28,(1,-1,0,-1,0,0)),(21,(1,-1,0,0,1,0)),(-1,(1,0,0,-1,-1,-1)),(-7,(1,0,0,-1,-1,0)),(72,(1,0,0,-1,0,-1)),(230,(1,0,0,-1,0,0)),(32,(1,0,0,0,0,-1)),(567,(1,0,0,0,0,0)),(32,(1,0,0,0,0,1))]
def typedRow614 : LPoly := [(6,(1,0,0,0,1,0)),(6,(1,1,0,-1,-1,-1)),(40,(1,1,0,-1,-1,0)),(21,(1,1,0,0,-1,0)),(1,(1,1,0,0,0,-1)),(72,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1))]
def typedRow615 : LPoly := ((typedRow611++typedRow612)++(typedRow613++typedRow614))
def typedRow616 : LPoly := [(4,(-1,-1,0,0,0,-1)),(48,(-1,-1,0,0,0,0)),(4,(-1,-1,0,0,0,1)),(1,(-1,-1,0,0,1,-1)),(20,(-1,-1,0,0,1,0)),(1,(-1,-1,0,0,1,1)),(22,(-1,-1,0,1,1,0)),(10,(-1,-1,0,1,1,1)),(9,(-1,0,0,0,-1,0)),(37,(-1,0,0,0,0,-1)),(217,(-1,0,0,0,0,0)),(37,(-1,0,0,0,0,1)),(82,(-1,0,0,1,0,0)),(49,(-1,0,0,1,0,1)),(-2,(-1,0,0,1,1,0)),(-2,(-1,0,0,1,1,1)),(1,(-1,1,0,0,-1,-1)),(20,(-1,1,0,0,-1,0)),(1,(-1,1,0,0,-1,1)),(13,(-1,1,0,1,0,0))]
def typedRow617 : LPoly := [(7,(-1,1,0,1,0,1)),(-3,(0,-1,0,-1,0,-1)),(-6,(0,-1,0,-1,0,0)),(13,(0,-1,0,0,0,-1)),(106,(0,-1,0,0,0,0)),(13,(0,-1,0,0,0,1)),(27,(0,-1,0,0,1,-1)),(141,(0,-1,0,0,1,0)),(27,(0,-1,0,0,1,1)),(7,(0,-1,0,1,1,0)),(1,(0,-1,0,1,1,1)),(1,(0,0,0,-1,-1,-1)),(4,(0,0,0,-1,-1,0)),(13,(0,0,0,-1,0,-1)),(28,(0,0,0,-1,0,0)),(3,(0,0,0,0,-1,-1)),(21,(0,0,0,0,-1,0)),(3,(0,0,0,0,-1,1)),(346,(0,0,0,0,0,-1)),(1851,(0,0,0,0,0,0))]
def typedRow618 : LPoly := [(346,(0,0,0,0,0,1)),(3,(0,0,0,0,1,-1)),(21,(0,0,0,0,1,0)),(3,(0,0,0,0,1,1)),(28,(0,0,0,1,0,0)),(13,(0,0,0,1,0,1)),(4,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(1,(0,1,0,-1,-1,-1)),(7,(0,1,0,-1,-1,0)),(27,(0,1,0,0,-1,-1)),(141,(0,1,0,0,-1,0)),(27,(0,1,0,0,-1,1)),(13,(0,1,0,0,0,-1)),(106,(0,1,0,0,0,0)),(13,(0,1,0,0,0,1)),(-6,(0,1,0,1,0,0)),(-3,(0,1,0,1,0,1)),(7,(1,-1,0,-1,0,-1)),(13,(1,-1,0,-1,0,0))]
def typedRow619 : LPoly := [(1,(1,-1,0,0,1,-1)),(20,(1,-1,0,0,1,0)),(1,(1,-1,0,0,1,1)),(-2,(1,0,0,-1,-1,-1)),(-2,(1,0,0,-1,-1,0)),(49,(1,0,0,-1,0,-1)),(82,(1,0,0,-1,0,0)),(37,(1,0,0,0,0,-1)),(217,(1,0,0,0,0,0)),(37,(1,0,0,0,0,1)),(9,(1,0,0,0,1,0)),(10,(1,1,0,-1,-1,-1)),(22,(1,1,0,-1,-1,0)),(1,(1,1,0,0,-1,-1)),(20,(1,1,0,0,-1,0)),(1,(1,1,0,0,-1,1)),(4,(1,1,0,0,0,-1)),(48,(1,1,0,0,0,0)),(4,(1,1,0,0,0,1))]
def typedRow620 : LPoly := ((typedRow616++typedRow617)++(typedRow618++typedRow619))
def typedRow621 : LPoly := [(3,(-1,-1,0,0,0,-1)),(9,(-1,-1,0,0,0,0)),(3,(-1,-1,0,0,0,1)),(2,(-1,-1,0,0,1,-1)),(4,(-1,-1,0,0,1,0)),(2,(-1,-1,0,0,1,1)),(4,(-1,-1,0,1,1,0)),(4,(-1,-1,0,1,1,1)),(1,(-1,0,0,0,-1,-1)),(2,(-1,0,0,0,-1,0)),(1,(-1,0,0,0,-1,1)),(11,(-1,0,0,0,0,-1)),(28,(-1,0,0,0,0,0)),(11,(-1,0,0,0,0,1)),(11,(-1,0,0,1,0,0)),(11,(-1,0,0,1,0,1)),(2,(-1,1,0,0,-1,-1)),(4,(-1,1,0,0,-1,0)),(2,(-1,1,0,0,-1,1)),(2,(-1,1,0,1,0,0))]
def typedRow622 : LPoly := [(2,(-1,1,0,1,0,1)),(-1,(0,-1,0,-1,0,-1)),(-1,(0,-1,0,-1,0,0)),(3,(0,-1,0,0,0,-1)),(11,(0,-1,0,0,0,0)),(3,(0,-1,0,0,0,1)),(7,(0,-1,0,0,1,-1)),(14,(0,-1,0,0,1,0)),(7,(0,-1,0,0,1,1)),(2,(0,-1,0,1,1,0)),(2,(0,-1,0,1,1,1)),(1,(0,0,0,-1,-1,-1)),(1,(0,0,0,-1,-1,0)),(5,(0,0,0,-1,0,-1)),(5,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,-1)),(2,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1)),(48,(0,0,0,0,0,-1)),(145,(0,0,0,0,0,0))]
def typedRow623 : LPoly := [(48,(0,0,0,0,0,1)),(1,(0,0,0,0,1,-1)),(2,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(5,(0,0,0,1,0,0)),(5,(0,0,0,1,0,1)),(1,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(2,(0,1,0,-1,-1,-1)),(2,(0,1,0,-1,-1,0)),(7,(0,1,0,0,-1,-1)),(14,(0,1,0,0,-1,0)),(7,(0,1,0,0,-1,1)),(3,(0,1,0,0,0,-1)),(11,(0,1,0,0,0,0)),(3,(0,1,0,0,0,1)),(-1,(0,1,0,1,0,0)),(-1,(0,1,0,1,0,1)),(2,(1,-1,0,-1,0,-1)),(2,(1,-1,0,-1,0,0))]
def typedRow624 : LPoly := [(2,(1,-1,0,0,1,-1)),(4,(1,-1,0,0,1,0)),(2,(1,-1,0,0,1,1)),(11,(1,0,0,-1,0,-1)),(11,(1,0,0,-1,0,0)),(11,(1,0,0,0,0,-1)),(28,(1,0,0,0,0,0)),(11,(1,0,0,0,0,1)),(1,(1,0,0,0,1,-1)),(2,(1,0,0,0,1,0)),(1,(1,0,0,0,1,1)),(4,(1,1,0,-1,-1,-1)),(4,(1,1,0,-1,-1,0)),(2,(1,1,0,0,-1,-1)),(4,(1,1,0,0,-1,0)),(2,(1,1,0,0,-1,1)),(3,(1,1,0,0,0,-1)),(9,(1,1,0,0,0,0)),(3,(1,1,0,0,0,1))]
def typedRow625 : LPoly := ((typedRow621++typedRow622)++(typedRow623++typedRow624))
def SixDet22S1_1_2_3_4_5_6_7_8_9_10Val : UPoly := [(0,typedRow595),(1,typedRow596),(2,typedRow597),(3,typedRow598),(4,typedRow599),(5,typedRow602),(6,typedRow606),(7,typedRow610),(8,typedRow615),(9,typedRow620),(10,typedRow625)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S1_1_2_3_4_5_6_7_8_9_10 : detFuel 10 SixDet22M [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] 1 = SixDet22S1_1_2_3_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.diag 3) (detFuel 9 SixDet22M [2, 3, 4, 5, 6, 7, 8, 9, 10] 2)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 9 SixDet22M [1, 3, 4, 5, 6, 7, 8, 9, 10] 2))) (addUP (negUP (mulEntry (Entry.off (0, 1, 0, 0, 0, 0)) (detFuel 9 SixDet22M [1, 2, 3, 5, 6, 7, 8, 9, 10] 2))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 9 SixDet22M [1, 2, 3, 4, 5, 7, 8, 9, 10] 2))) ([])))) = SixDet22S1_1_2_3_4_5_6_7_8_9_10Val
  rw [SixDet22S2_2_3_4_5_6_7_8_9_10, SixDet22S2_1_3_4_5_6_7_8_9_10, SixDet22S2_1_2_3_5_6_7_8_9_10, SixDet22S2_1_2_3_4_5_7_8_9_10]
  all_goals decide +kernel

def typedRow626 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow627 : LPoly := [(28,(0,0,0,0,0,0))]
def typedRow628 : LPoly := [(337,(0,0,0,0,0,0))]
def typedRow629 : LPoly := [(1,(-1,0,0,0,0,0)),(1,(-1,0,0,1,0,0)),(1,(0,-1,0,0,0,0)),(1,(0,-1,0,0,1,0)),(1,(0,0,0,0,0,-1)),(2292,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(1,(0,1,0,0,-1,0)),(1,(0,1,0,0,0,0)),(1,(1,0,0,-1,0,0)),(1,(1,0,0,0,0,0))]
def typedRow630 : LPoly := [(19,(-1,0,0,0,0,0)),(16,(-1,0,0,1,0,0)),(17,(0,-1,0,0,0,0)),(18,(0,-1,0,0,1,0)),(20,(0,0,0,0,0,-1)),(9736,(0,0,0,0,0,0)),(20,(0,0,0,0,0,1)),(18,(0,1,0,0,-1,0)),(17,(0,1,0,0,0,0)),(16,(1,0,0,-1,0,0)),(19,(1,0,0,0,0,0))]
def typedRow631 : LPoly := [(1,(-1,-1,0,0,0,0)),(1,(-1,-1,0,1,1,0)),(147,(-1,0,0,0,0,0)),(105,(-1,0,0,1,0,0)),(1,(-1,0,0,1,0,1)),(1,(-1,1,0,1,0,0)),(118,(0,-1,0,0,0,0)),(132,(0,-1,0,0,1,0)),(1,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,0)),(163,(0,0,0,0,0,-1)),(26931,(0,0,0,0,0,0)),(163,(0,0,0,0,0,1)),(1,(0,0,0,0,1,0)),(1,(0,0,0,1,0,0)),(132,(0,1,0,0,-1,0)),(118,(0,1,0,0,0,0)),(1,(1,-1,0,-1,0,0)),(1,(1,0,0,-1,0,-1)),(105,(1,0,0,-1,0,0))]
def typedRow632 : LPoly := [(147,(1,0,0,0,0,0)),(1,(1,1,0,-1,-1,0)),(1,(1,1,0,0,0,0))]
def typedRow633 : LPoly := (typedRow631++typedRow632)
def typedRow634 : LPoly := [(13,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,1,0)),(11,(-1,-1,0,1,1,0)),(1,(-1,0,0,0,0,-1)),(600,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1)),(366,(-1,0,0,1,0,0)),(13,(-1,0,0,1,0,1)),(-1,(-1,0,0,1,1,0)),(1,(-1,1,0,0,-1,0)),(10,(-1,1,0,1,0,0)),(-1,(0,-1,0,-1,0,0)),(1,(0,-1,0,0,0,-1)),(434,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(1,(0,-1,0,0,1,-1)),(511,(0,-1,0,0,1,0)),(1,(0,-1,0,0,1,1)),(12,(0,0,0,-1,0,0)),(12,(0,0,0,0,-1,0))]
def typedRow635 : LPoly := [(703,(0,0,0,0,0,-1)),(49019,(0,0,0,0,0,0)),(703,(0,0,0,0,0,1)),(12,(0,0,0,0,1,0)),(12,(0,0,0,1,0,0)),(1,(0,1,0,0,-1,-1)),(511,(0,1,0,0,-1,0)),(1,(0,1,0,0,-1,1)),(1,(0,1,0,0,0,-1)),(434,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(-1,(0,1,0,1,0,0)),(10,(1,-1,0,-1,0,0)),(1,(1,-1,0,0,1,0)),(-1,(1,0,0,-1,-1,0)),(13,(1,0,0,-1,0,-1)),(366,(1,0,0,-1,0,0)),(1,(1,0,0,0,0,-1)),(600,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1))]
def typedRow636 : LPoly := [(11,(1,1,0,-1,-1,0)),(1,(1,1,0,0,-1,0)),(13,(1,1,0,0,0,0))]
def typedRow637 : LPoly := (typedRow634++(typedRow635++typedRow636))
def typedRow638 : LPoly := [(65,(-1,-1,0,0,0,0)),(10,(-1,-1,0,0,1,0)),(47,(-1,-1,0,1,1,0)),(1,(-1,-1,0,1,1,1)),(1,(-1,0,0,0,-1,0)),(12,(-1,0,0,0,0,-1)),(1397,(-1,0,0,0,0,0)),(12,(-1,0,0,0,0,1)),(732,(-1,0,0,1,0,0)),(65,(-1,0,0,1,0,1)),(-7,(-1,0,0,1,1,0)),(10,(-1,1,0,0,-1,0)),(39,(-1,1,0,1,0,0)),(1,(-1,1,0,1,0,1)),(-8,(0,-1,0,-1,0,0)),(9,(0,-1,0,0,0,-1)),(914,(0,-1,0,0,0,0)),(9,(0,-1,0,0,0,1)),(11,(0,-1,0,0,1,-1)),(1128,(0,-1,0,0,1,0))]
def typedRow639 : LPoly := [(11,(0,-1,0,0,1,1)),(1,(0,-1,0,1,1,0)),(1,(0,0,0,-1,-1,0)),(1,(0,0,0,-1,0,-1)),(55,(0,0,0,-1,0,0)),(54,(0,0,0,0,-1,0)),(1739,(0,0,0,0,0,-1)),(57904,(0,0,0,0,0,0)),(1739,(0,0,0,0,0,1)),(54,(0,0,0,0,1,0)),(55,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(1,(0,0,0,1,1,0)),(1,(0,1,0,-1,-1,0)),(11,(0,1,0,0,-1,-1)),(1128,(0,1,0,0,-1,0)),(11,(0,1,0,0,-1,1)),(9,(0,1,0,0,0,-1)),(914,(0,1,0,0,0,0)),(9,(0,1,0,0,0,1))]
def typedRow640 : LPoly := [(-8,(0,1,0,1,0,0)),(1,(1,-1,0,-1,0,-1)),(39,(1,-1,0,-1,0,0)),(10,(1,-1,0,0,1,0)),(-7,(1,0,0,-1,-1,0)),(65,(1,0,0,-1,0,-1)),(732,(1,0,0,-1,0,0)),(12,(1,0,0,0,0,-1)),(1397,(1,0,0,0,0,0)),(12,(1,0,0,0,0,1)),(1,(1,0,0,0,1,0)),(1,(1,1,0,-1,-1,-1)),(47,(1,1,0,-1,-1,0)),(10,(1,1,0,0,-1,0)),(65,(1,1,0,0,0,0))]
def typedRow641 : LPoly := (typedRow638++(typedRow639++typedRow640))
def typedRow642 : LPoly := [(1,(-1,-1,0,0,0,-1)),(158,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,0,1)),(37,(-1,-1,0,0,1,0)),(98,(-1,-1,0,1,1,0)),(8,(-1,-1,0,1,1,1)),(8,(-1,0,0,0,-1,0)),(52,(-1,0,0,0,0,-1)),(1865,(-1,0,0,0,0,0)),(52,(-1,0,0,0,0,1)),(846,(-1,0,0,1,0,0)),(158,(-1,0,0,1,0,1)),(-17,(-1,0,0,1,1,0)),(-1,(-1,0,0,1,1,1)),(37,(-1,1,0,0,-1,0)),(74,(-1,1,0,1,0,0)),(7,(-1,1,0,1,0,1)),(-1,(0,-1,0,-1,0,-1)),(-23,(0,-1,0,-1,0,0)),(30,(0,-1,0,0,0,-1))]
def typedRow643 : LPoly := [(1106,(0,-1,0,0,0,0)),(30,(0,-1,0,0,0,1)),(44,(0,-1,0,0,1,-1)),(1423,(0,-1,0,0,1,0)),(44,(0,-1,0,0,1,1)),(7,(0,-1,0,1,1,0)),(6,(0,0,0,-1,-1,0)),(9,(0,0,0,-1,0,-1)),(121,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,-1)),(114,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1)),(2488,(0,0,0,0,0,-1)),(42646,(0,0,0,0,0,0)),(2488,(0,0,0,0,0,1)),(1,(0,0,0,0,1,-1)),(114,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(121,(0,0,0,1,0,0)),(9,(0,0,0,1,0,1))]
def typedRow644 : LPoly := [(6,(0,0,0,1,1,0)),(7,(0,1,0,-1,-1,0)),(44,(0,1,0,0,-1,-1)),(1423,(0,1,0,0,-1,0)),(44,(0,1,0,0,-1,1)),(30,(0,1,0,0,0,-1)),(1106,(0,1,0,0,0,0)),(30,(0,1,0,0,0,1)),(-23,(0,1,0,1,0,0)),(-1,(0,1,0,1,0,1)),(7,(1,-1,0,-1,0,-1)),(74,(1,-1,0,-1,0,0)),(37,(1,-1,0,0,1,0)),(-1,(1,0,0,-1,-1,-1)),(-17,(1,0,0,-1,-1,0)),(158,(1,0,0,-1,0,-1)),(846,(1,0,0,-1,0,0)),(52,(1,0,0,0,0,-1)),(1865,(1,0,0,0,0,0)),(52,(1,0,0,0,0,1))]
def typedRow645 : LPoly := [(8,(1,0,0,0,1,0)),(8,(1,1,0,-1,-1,-1)),(98,(1,1,0,-1,-1,0)),(37,(1,1,0,0,-1,0)),(1,(1,1,0,0,0,-1)),(158,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1))]
def typedRow646 : LPoly := ((typedRow642++typedRow643)++(typedRow644++typedRow645))
def typedRow647 : LPoly := [(6,(-1,-1,0,0,0,-1)),(192,(-1,-1,0,0,0,0)),(6,(-1,-1,0,0,0,1)),(1,(-1,-1,0,0,1,-1)),(62,(-1,-1,0,0,1,0)),(1,(-1,-1,0,0,1,1)),(102,(-1,-1,0,1,1,0)),(22,(-1,-1,0,1,1,1)),(21,(-1,0,0,0,-1,0)),(101,(-1,0,0,0,0,-1)),(1351,(-1,0,0,0,0,0)),(101,(-1,0,0,0,0,1)),(542,(-1,0,0,1,0,0)),(193,(-1,0,0,1,0,1)),(-16,(-1,0,0,1,1,0)),(-4,(-1,0,0,1,1,1)),(1,(-1,1,0,0,-1,-1)),(62,(-1,1,0,0,-1,0)),(1,(-1,1,0,0,-1,1)),(69,(-1,1,0,1,0,0))]
def typedRow648 : LPoly := [(17,(-1,1,0,1,0,1)),(-5,(0,-1,0,-1,0,-1)),(-28,(0,-1,0,-1,0,0)),(45,(0,-1,0,0,0,-1)),(726,(0,-1,0,0,0,0)),(45,(0,-1,0,0,0,1)),(79,(0,-1,0,0,1,-1)),(963,(0,-1,0,0,1,0)),(79,(0,-1,0,0,1,1)),(17,(0,-1,0,1,1,0)),(1,(0,-1,0,1,1,1)),(1,(0,0,0,-1,-1,-1)),(12,(0,0,0,-1,-1,0)),(27,(0,0,0,-1,0,-1)),(130,(0,0,0,-1,0,0)),(5,(0,0,0,0,-1,-1)),(113,(0,0,0,0,-1,0)),(5,(0,0,0,0,-1,1)),(1958,(0,0,0,0,0,-1)),(18127,(0,0,0,0,0,0))]
def typedRow649 : LPoly := [(1958,(0,0,0,0,0,1)),(5,(0,0,0,0,1,-1)),(113,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(130,(0,0,0,1,0,0)),(27,(0,0,0,1,0,1)),(12,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(1,(0,1,0,-1,-1,-1)),(17,(0,1,0,-1,-1,0)),(79,(0,1,0,0,-1,-1)),(963,(0,1,0,0,-1,0)),(79,(0,1,0,0,-1,1)),(45,(0,1,0,0,0,-1)),(726,(0,1,0,0,0,0)),(45,(0,1,0,0,0,1)),(-28,(0,1,0,1,0,0)),(-5,(0,1,0,1,0,1)),(17,(1,-1,0,-1,0,-1)),(69,(1,-1,0,-1,0,0))]
def typedRow650 : LPoly := [(1,(1,-1,0,0,1,-1)),(62,(1,-1,0,0,1,0)),(1,(1,-1,0,0,1,1)),(-4,(1,0,0,-1,-1,-1)),(-16,(1,0,0,-1,-1,0)),(193,(1,0,0,-1,0,-1)),(542,(1,0,0,-1,0,0)),(101,(1,0,0,0,0,-1)),(1351,(1,0,0,0,0,0)),(101,(1,0,0,0,0,1)),(21,(1,0,0,0,1,0)),(22,(1,1,0,-1,-1,-1)),(102,(1,1,0,-1,-1,0)),(1,(1,1,0,0,-1,-1)),(62,(1,1,0,0,-1,0)),(1,(1,1,0,0,-1,1)),(6,(1,1,0,0,0,-1)),(192,(1,1,0,0,0,0)),(6,(1,1,0,0,0,1))]
def typedRow651 : LPoly := ((typedRow647++typedRow648)++(typedRow649++typedRow650))
def typedRow652 : LPoly := [(11,(-1,-1,0,0,0,-1)),(105,(-1,-1,0,0,0,0)),(11,(-1,-1,0,0,0,1)),(4,(-1,-1,0,0,1,-1)),(44,(-1,-1,0,0,1,0)),(4,(-1,-1,0,0,1,1)),(48,(-1,-1,0,1,1,0)),(24,(-1,-1,0,1,1,1)),(1,(-1,0,0,0,-1,-1)),(20,(-1,0,0,0,-1,0)),(1,(-1,0,0,0,-1,1)),(85,(-1,0,0,0,0,-1)),(462,(-1,0,0,0,0,0)),(85,(-1,0,0,0,0,1)),(175,(-1,0,0,1,0,0)),(109,(-1,0,0,1,0,1)),(-4,(-1,0,0,1,1,0)),(-4,(-1,0,0,1,1,1)),(4,(-1,1,0,0,-1,-1)),(44,(-1,1,0,0,-1,0))]
def typedRow653 : LPoly := [(4,(-1,1,0,0,-1,1)),(28,(-1,1,0,1,0,0)),(16,(-1,1,0,1,0,1)),(-7,(0,-1,0,-1,0,-1)),(-13,(0,-1,0,-1,0,0)),(29,(0,-1,0,0,0,-1)),(223,(0,-1,0,0,0,0)),(29,(0,-1,0,0,0,1)),(61,(0,-1,0,0,1,-1)),(296,(0,-1,0,0,1,0)),(61,(0,-1,0,0,1,1)),(16,(0,-1,0,1,1,0)),(4,(0,-1,0,1,1,1)),(3,(0,0,0,-1,-1,-1)),(9,(0,0,0,-1,-1,0)),(31,(0,0,0,-1,0,-1)),(61,(0,0,0,-1,0,0)),(7,(0,0,0,0,-1,-1)),(44,(0,0,0,0,-1,0)),(7,(0,0,0,0,-1,1))]
def typedRow654 : LPoly := [(740,(0,0,0,0,0,-1)),(3847,(0,0,0,0,0,0)),(740,(0,0,0,0,0,1)),(7,(0,0,0,0,1,-1)),(44,(0,0,0,0,1,0)),(7,(0,0,0,0,1,1)),(61,(0,0,0,1,0,0)),(31,(0,0,0,1,0,1)),(9,(0,0,0,1,1,0)),(3,(0,0,0,1,1,1)),(4,(0,1,0,-1,-1,-1)),(16,(0,1,0,-1,-1,0)),(61,(0,1,0,0,-1,-1)),(296,(0,1,0,0,-1,0)),(61,(0,1,0,0,-1,1)),(29,(0,1,0,0,0,-1)),(223,(0,1,0,0,0,0)),(29,(0,1,0,0,0,1)),(-13,(0,1,0,1,0,0)),(-7,(0,1,0,1,0,1))]
def typedRow655 : LPoly := [(16,(1,-1,0,-1,0,-1)),(28,(1,-1,0,-1,0,0)),(4,(1,-1,0,0,1,-1)),(44,(1,-1,0,0,1,0)),(4,(1,-1,0,0,1,1)),(-4,(1,0,0,-1,-1,-1)),(-4,(1,0,0,-1,-1,0)),(109,(1,0,0,-1,0,-1)),(175,(1,0,0,-1,0,0)),(85,(1,0,0,0,0,-1)),(462,(1,0,0,0,0,0)),(85,(1,0,0,0,0,1)),(1,(1,0,0,0,1,-1)),(20,(1,0,0,0,1,0)),(1,(1,0,0,0,1,1)),(24,(1,1,0,-1,-1,-1)),(48,(1,1,0,-1,-1,0)),(4,(1,1,0,0,-1,-1)),(44,(1,1,0,0,-1,0)),(4,(1,1,0,0,-1,1))]
def typedRow656 : LPoly := [(11,(1,1,0,0,0,-1)),(105,(1,1,0,0,0,0)),(11,(1,1,0,0,0,1))]
def typedRow657 : LPoly := ((typedRow652++typedRow653)++(typedRow654++(typedRow655++typedRow656)))
def typedRow658 : LPoly := [(6,(-1,-1,0,0,0,-1)),(18,(-1,-1,0,0,0,0)),(6,(-1,-1,0,0,0,1)),(4,(-1,-1,0,0,1,-1)),(8,(-1,-1,0,0,1,0)),(4,(-1,-1,0,0,1,1)),(8,(-1,-1,0,1,1,0)),(8,(-1,-1,0,1,1,1)),(2,(-1,0,0,0,-1,-1)),(4,(-1,0,0,0,-1,0)),(2,(-1,0,0,0,-1,1)),(22,(-1,0,0,0,0,-1)),(56,(-1,0,0,0,0,0)),(22,(-1,0,0,0,0,1)),(22,(-1,0,0,1,0,0)),(22,(-1,0,0,1,0,1)),(4,(-1,1,0,0,-1,-1)),(8,(-1,1,0,0,-1,0)),(4,(-1,1,0,0,-1,1)),(4,(-1,1,0,1,0,0))]
def typedRow659 : LPoly := [(4,(-1,1,0,1,0,1)),(-2,(0,-1,0,-1,0,-1)),(-2,(0,-1,0,-1,0,0)),(6,(0,-1,0,0,0,-1)),(22,(0,-1,0,0,0,0)),(6,(0,-1,0,0,0,1)),(14,(0,-1,0,0,1,-1)),(28,(0,-1,0,0,1,0)),(14,(0,-1,0,0,1,1)),(4,(0,-1,0,1,1,0)),(4,(0,-1,0,1,1,1)),(2,(0,0,0,-1,-1,-1)),(2,(0,0,0,-1,-1,0)),(10,(0,0,0,-1,0,-1)),(10,(0,0,0,-1,0,0)),(2,(0,0,0,0,-1,-1)),(4,(0,0,0,0,-1,0)),(2,(0,0,0,0,-1,1)),(96,(0,0,0,0,0,-1)),(290,(0,0,0,0,0,0))]
def typedRow660 : LPoly := [(96,(0,0,0,0,0,1)),(2,(0,0,0,0,1,-1)),(4,(0,0,0,0,1,0)),(2,(0,0,0,0,1,1)),(10,(0,0,0,1,0,0)),(10,(0,0,0,1,0,1)),(2,(0,0,0,1,1,0)),(2,(0,0,0,1,1,1)),(4,(0,1,0,-1,-1,-1)),(4,(0,1,0,-1,-1,0)),(14,(0,1,0,0,-1,-1)),(28,(0,1,0,0,-1,0)),(14,(0,1,0,0,-1,1)),(6,(0,1,0,0,0,-1)),(22,(0,1,0,0,0,0)),(6,(0,1,0,0,0,1)),(-2,(0,1,0,1,0,0)),(-2,(0,1,0,1,0,1)),(4,(1,-1,0,-1,0,-1)),(4,(1,-1,0,-1,0,0))]
def typedRow661 : LPoly := [(4,(1,-1,0,0,1,-1)),(8,(1,-1,0,0,1,0)),(4,(1,-1,0,0,1,1)),(22,(1,0,0,-1,0,-1)),(22,(1,0,0,-1,0,0)),(22,(1,0,0,0,0,-1)),(56,(1,0,0,0,0,0)),(22,(1,0,0,0,0,1)),(2,(1,0,0,0,1,-1)),(4,(1,0,0,0,1,0)),(2,(1,0,0,0,1,1)),(8,(1,1,0,-1,-1,-1)),(8,(1,1,0,-1,-1,0)),(4,(1,1,0,0,-1,-1)),(8,(1,1,0,0,-1,0)),(4,(1,1,0,0,-1,1)),(6,(1,1,0,0,0,-1)),(18,(1,1,0,0,0,0)),(6,(1,1,0,0,0,1))]
def typedRow662 : LPoly := ((typedRow658++typedRow659)++(typedRow660++typedRow661))
def SixDet22RootTerm0Val : UPoly := [(0,typedRow626),(1,typedRow627),(2,typedRow628),(3,typedRow629),(4,typedRow630),(5,typedRow633),(6,typedRow637),(7,typedRow641),(8,typedRow646),(9,typedRow651),(10,typedRow657),(11,typedRow662)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22RootTerm0Eq : mulEntry (Entry.diag 2) SixDet22S1_1_2_3_4_5_6_7_8_9_10Val = SixDet22RootTerm0Val := by decide +kernel

def typedRow663 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow664 : LPoly := [(1,(0,0,-1,0,0,0)),(-23,(0,0,0,0,0,0))]
def typedRow665 : LPoly := [(19,(0,0,-1,0,0,0)),(-219,(0,0,0,0,0,0))]
def typedRow666 : LPoly := [(-1,(-1,0,0,0,0,0)),(-1,(-1,0,0,1,0,0)),(1,(0,-1,-1,0,0,0)),(-1,(0,-1,0,0,1,0)),(144,(0,0,-1,0,0,0)),(-1,(0,0,0,0,0,-1)),(-1123,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(1,(0,1,-1,0,-1,0)),(-1,(0,1,0,0,-1,0)),(-1,(1,0,0,-1,0,0)),(-1,(1,0,0,0,0,0))]
def typedRow667 : LPoly := [(1,(-1,0,-1,0,0,0)),(1,(-1,0,-1,1,0,0)),(-14,(-1,0,0,0,0,0)),(-11,(-1,0,0,1,0,0)),(13,(0,-1,-1,0,0,0)),(-14,(0,-1,0,0,1,0)),(-1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,0,-1)),(561,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(-15,(0,0,0,0,0,-1)),(-3376,(0,0,0,0,0,0)),(-15,(0,0,0,0,0,1)),(14,(0,1,-1,0,-1,0)),(-14,(0,1,0,0,-1,0)),(1,(1,0,-1,-1,0,0)),(1,(1,0,-1,0,0,0)),(-11,(1,0,0,-1,0,0)),(-14,(1,0,0,0,0,0))]
def typedRow668 : LPoly := [(1,(-1,-1,-1,0,0,0)),(-1,(-1,-1,0,1,1,0)),(10,(-1,0,-1,0,0,0)),(8,(-1,0,-1,1,0,0)),(-73,(-1,0,0,0,0,0)),(-46,(-1,0,0,1,0,0)),(-1,(-1,0,0,1,0,1)),(63,(0,-1,-1,0,0,0)),(-73,(0,-1,0,0,1,0)),(-10,(0,0,-1,0,-1,0)),(11,(0,0,-1,0,0,-1)),(1206,(0,0,-1,0,0,0)),(11,(0,0,-1,0,0,1)),(-1,(0,0,0,-1,0,0)),(-85,(0,0,0,0,0,-1)),(-6066,(0,0,0,0,0,0)),(-85,(0,0,0,0,0,1)),(-1,(0,0,0,1,0,0)),(73,(0,1,-1,0,-1,0)),(-73,(0,1,0,0,-1,0))]
def typedRow669 : LPoly := [(1,(1,-1,-1,-1,0,0)),(1,(1,0,-1,-1,-1,0)),(8,(1,0,-1,-1,0,0)),(10,(1,0,-1,0,0,0)),(-1,(1,0,0,-1,0,-1)),(-46,(1,0,0,-1,0,0)),(-73,(1,0,0,0,0,0)),(1,(1,1,-1,-1,-1,0)),(-1,(1,1,0,-1,-1,0))]
def typedRow670 : LPoly := (typedRow668++typedRow669)
def typedRow671 : LPoly := [(9,(-1,-1,-1,0,0,0)),(-1,(-1,-1,0,0,1,0)),(-7,(-1,-1,0,1,1,0)),(-1,(-1,0,-1,0,-1,0)),(33,(-1,0,-1,0,0,0)),(23,(-1,0,-1,1,0,0)),(1,(-1,0,-1,1,0,1)),(-1,(-1,0,0,0,0,-1)),(-176,(-1,0,0,0,0,0)),(-1,(-1,0,0,0,0,1)),(-91,(-1,0,0,1,0,0)),(-8,(-1,0,0,1,0,1)),(1,(-1,1,-1,0,-1,0)),(-1,(-1,1,0,0,-1,0)),(-1,(0,-1,-1,-1,0,0)),(1,(0,-1,-1,0,0,-1)),(143,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1)),(-1,(0,-1,0,0,1,-1)),(-176,(0,-1,0,0,1,0))]
def typedRow672 : LPoly := [(-1,(0,-1,0,0,1,1)),(-1,(0,0,-1,-1,-1,0)),(1,(0,0,-1,-1,0,0)),(-34,(0,0,-1,0,-1,0)),(42,(0,0,-1,0,0,-1)),(1426,(0,0,-1,0,0,0)),(42,(0,0,-1,0,0,1)),(1,(0,0,-1,1,0,0)),(-7,(0,0,0,-1,0,0)),(-228,(0,0,0,0,0,-1)),(-6363,(0,0,0,0,0,0)),(-228,(0,0,0,0,0,1)),(-7,(0,0,0,1,0,0)),(1,(0,1,-1,0,-1,-1)),(176,(0,1,-1,0,-1,0)),(1,(0,1,-1,0,-1,1)),(-1,(0,1,0,0,-1,-1)),(-176,(0,1,0,0,-1,0)),(-1,(0,1,0,0,-1,1)),(6,(1,-1,-1,-1,0,0))]
def typedRow673 : LPoly := [(-1,(1,-1,0,0,1,0)),(6,(1,0,-1,-1,-1,0)),(1,(1,0,-1,-1,0,-1)),(23,(1,0,-1,-1,0,0)),(33,(1,0,-1,0,0,0)),(-8,(1,0,0,-1,0,-1)),(-91,(1,0,0,-1,0,0)),(-1,(1,0,0,0,0,-1)),(-176,(1,0,0,0,0,0)),(-1,(1,0,0,0,0,1)),(7,(1,1,-1,-1,-1,0)),(1,(1,1,-1,0,-1,0)),(-7,(1,1,0,-1,-1,0)),(-1,(1,1,0,0,-1,0))]
def typedRow674 : LPoly := (typedRow671++(typedRow672++typedRow673))
def typedRow675 : LPoly := [(26,(-1,-1,-1,0,0,0)),(-6,(-1,-1,0,0,1,0)),(-16,(-1,-1,0,1,1,0)),(-1,(-1,-1,0,1,1,1)),(-6,(-1,0,-1,0,-1,0)),(1,(-1,0,-1,0,0,-1)),(42,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,0,1)),(29,(-1,0,-1,1,0,0)),(5,(-1,0,-1,1,0,1)),(-7,(-1,0,0,0,0,-1)),(-197,(-1,0,0,0,0,0)),(-7,(-1,0,0,0,0,1)),(-87,(-1,0,0,1,0,0)),(-21,(-1,0,0,1,0,1)),(6,(-1,1,-1,0,-1,0)),(-6,(-1,1,0,0,-1,0)),(-4,(0,-1,-1,-1,0,0)),(5,(0,-1,-1,0,0,-1)),(154,(0,-1,-1,0,0,0))]
def typedRow676 : LPoly := [(5,(0,-1,-1,0,0,1)),(-7,(0,-1,0,0,1,-1)),(-196,(0,-1,0,0,1,0)),(-7,(0,-1,0,0,1,1)),(-1,(0,-1,0,1,1,0)),(-5,(0,0,-1,-1,-1,0)),(4,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,-1,-1)),(-46,(0,0,-1,0,-1,0)),(-1,(0,0,-1,0,-1,1)),(67,(0,0,-1,0,0,-1)),(872,(0,0,-1,0,0,0)),(67,(0,0,-1,0,0,1)),(4,(0,0,-1,1,0,0)),(-1,(0,0,0,-1,0,-1)),(-15,(0,0,0,-1,0,0)),(-295,(0,0,0,0,0,-1)),(-3642,(0,0,0,0,0,0)),(-295,(0,0,0,0,0,1)),(-15,(0,0,0,1,0,0))]
def typedRow677 : LPoly := [(-1,(0,0,0,1,0,1)),(1,(0,1,-1,-1,-1,0)),(7,(0,1,-1,0,-1,-1)),(196,(0,1,-1,0,-1,0)),(7,(0,1,-1,0,-1,1)),(-1,(0,1,0,-1,-1,0)),(-7,(0,1,0,0,-1,-1)),(-196,(0,1,0,0,-1,0)),(-7,(0,1,0,0,-1,1)),(1,(1,-1,-1,-1,0,-1)),(12,(1,-1,-1,-1,0,0)),(-6,(1,-1,0,0,1,0)),(1,(1,0,-1,-1,-1,-1)),(12,(1,0,-1,-1,-1,0)),(5,(1,0,-1,-1,0,-1)),(29,(1,0,-1,-1,0,0)),(1,(1,0,-1,0,0,-1)),(42,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(-21,(1,0,0,-1,0,-1))]
def typedRow678 : LPoly := [(-87,(1,0,0,-1,0,0)),(-7,(1,0,0,0,0,-1)),(-197,(1,0,0,0,0,0)),(-7,(1,0,0,0,0,1)),(1,(1,1,-1,-1,-1,-1)),(16,(1,1,-1,-1,-1,0)),(6,(1,1,-1,0,-1,0)),(-1,(1,1,0,-1,-1,-1)),(-16,(1,1,0,-1,-1,0)),(-6,(1,1,0,0,-1,0))]
def typedRow679 : LPoly := ((typedRow675++typedRow676)++(typedRow677++typedRow678))
def typedRow680 : LPoly := [(1,(-1,-1,-1,0,0,-1)),(27,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,0,0,1)),(-9,(-1,-1,0,0,1,0)),(-13,(-1,-1,0,1,1,0)),(-4,(-1,-1,0,1,1,1)),(-9,(-1,0,-1,0,-1,0)),(3,(-1,0,-1,0,0,-1)),(18,(-1,0,-1,0,0,0)),(3,(-1,0,-1,0,0,1)),(16,(-1,0,-1,1,0,0)),(7,(-1,0,-1,1,0,1)),(-13,(-1,0,0,0,0,-1)),(-90,(-1,0,0,0,0,0)),(-13,(-1,0,0,0,0,1)),(-38,(-1,0,0,1,0,0)),(-20,(-1,0,0,1,0,1)),(9,(-1,1,-1,0,-1,0)),(-9,(-1,1,0,0,-1,0)),(-1,(0,-1,-1,-1,0,-1))]
def typedRow681 : LPoly := [(-4,(0,-1,-1,-1,0,0)),(7,(0,-1,-1,0,0,-1)),(69,(0,-1,-1,0,0,0)),(7,(0,-1,-1,0,0,1)),(-13,(0,-1,0,0,1,-1)),(-86,(0,-1,0,0,1,0)),(-13,(0,-1,0,0,1,1)),(-3,(0,-1,0,1,1,0)),(-1,(0,0,-1,-1,-1,-1)),(-7,(0,0,-1,-1,-1,0)),(1,(0,0,-1,-1,0,-1)),(4,(0,0,-1,-1,0,0)),(-3,(0,0,-1,0,-1,-1)),(-21,(0,0,-1,0,-1,0)),(-3,(0,0,-1,0,-1,1)),(41,(0,0,-1,0,0,-1)),(239,(0,0,-1,0,0,0)),(41,(0,0,-1,0,0,1)),(4,(0,0,-1,1,0,0)),(1,(0,0,-1,1,0,1))]
def typedRow682 : LPoly := [(-4,(0,0,0,-1,0,-1)),(-10,(0,0,0,-1,0,0)),(-165,(0,0,0,0,0,-1)),(-993,(0,0,0,0,0,0)),(-165,(0,0,0,0,0,1)),(-10,(0,0,0,1,0,0)),(-4,(0,0,0,1,0,1)),(3,(0,1,-1,-1,-1,0)),(13,(0,1,-1,0,-1,-1)),(86,(0,1,-1,0,-1,0)),(13,(0,1,-1,0,-1,1)),(-3,(0,1,0,-1,-1,0)),(-13,(0,1,0,0,-1,-1)),(-86,(0,1,0,0,-1,0)),(-13,(0,1,0,0,-1,1)),(3,(1,-1,-1,-1,0,-1)),(9,(1,-1,-1,-1,0,0)),(-9,(1,-1,0,0,1,0)),(3,(1,0,-1,-1,-1,-1)),(9,(1,0,-1,-1,-1,0))]
def typedRow683 : LPoly := [(7,(1,0,-1,-1,0,-1)),(16,(1,0,-1,-1,0,0)),(3,(1,0,-1,0,0,-1)),(18,(1,0,-1,0,0,0)),(3,(1,0,-1,0,0,1)),(-20,(1,0,0,-1,0,-1)),(-38,(1,0,0,-1,0,0)),(-13,(1,0,0,0,0,-1)),(-90,(1,0,0,0,0,0)),(-13,(1,0,0,0,0,1)),(4,(1,1,-1,-1,-1,-1)),(13,(1,1,-1,-1,-1,0)),(9,(1,1,-1,0,-1,0)),(-4,(1,1,0,-1,-1,-1)),(-13,(1,1,0,-1,-1,0)),(-9,(1,1,0,0,-1,0))]
def typedRow684 : LPoly := ((typedRow680++typedRow681)++(typedRow682++typedRow683))
def typedRow685 : LPoly := [(2,(-1,-1,-1,0,0,-1)),(7,(-1,-1,-1,0,0,0)),(2,(-1,-1,-1,0,0,1)),(-1,(-1,-1,0,0,1,-1)),(-2,(-1,-1,0,0,1,0)),(-1,(-1,-1,0,0,1,1)),(-3,(-1,-1,0,1,1,0)),(-3,(-1,-1,0,1,1,1)),(-1,(-1,0,-1,0,-1,-1)),(-2,(-1,0,-1,0,-1,0)),(-1,(-1,0,-1,0,-1,1)),(1,(-1,0,-1,0,0,-1)),(2,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,0,1)),(3,(-1,0,-1,1,0,0)),(3,(-1,0,-1,1,0,1)),(-5,(-1,0,0,0,0,-1)),(-13,(-1,0,0,0,0,0)),(-5,(-1,0,0,0,0,1)),(-6,(-1,0,0,1,0,0))]
def typedRow686 : LPoly := [(-6,(-1,0,0,1,0,1)),(1,(-1,1,-1,0,-1,-1)),(2,(-1,1,-1,0,-1,0)),(1,(-1,1,-1,0,-1,1)),(-1,(-1,1,0,0,-1,-1)),(-2,(-1,1,0,0,-1,0)),(-1,(-1,1,0,0,-1,1)),(-1,(0,-1,-1,-1,0,-1)),(-1,(0,-1,-1,-1,0,0)),(2,(0,-1,-1,0,0,-1)),(9,(0,-1,-1,0,0,0)),(2,(0,-1,-1,0,0,1)),(-5,(0,-1,0,0,1,-1)),(-10,(0,-1,0,0,1,0)),(-5,(0,-1,0,0,1,1)),(-1,(0,-1,0,1,1,0)),(-1,(0,-1,0,1,1,1)),(-2,(0,0,-1,-1,-1,-1)),(-2,(0,0,-1,-1,-1,0)),(1,(0,0,-1,-1,0,-1))]
def typedRow687 : LPoly := [(1,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,-1,-1)),(-2,(0,0,-1,0,-1,0)),(-1,(0,0,-1,0,-1,1)),(7,(0,0,-1,0,0,-1)),(20,(0,0,-1,0,0,0)),(7,(0,0,-1,0,0,1)),(1,(0,0,-1,1,0,0)),(1,(0,0,-1,1,0,1)),(-2,(0,0,0,-1,0,-1)),(-2,(0,0,0,-1,0,0)),(-30,(0,0,0,0,0,-1)),(-92,(0,0,0,0,0,0)),(-30,(0,0,0,0,0,1)),(-2,(0,0,0,1,0,0)),(-2,(0,0,0,1,0,1)),(1,(0,1,-1,-1,-1,-1)),(1,(0,1,-1,-1,-1,0)),(5,(0,1,-1,0,-1,-1)),(10,(0,1,-1,0,-1,0))]
def typedRow688 : LPoly := [(5,(0,1,-1,0,-1,1)),(-1,(0,1,0,-1,-1,-1)),(-1,(0,1,0,-1,-1,0)),(-5,(0,1,0,0,-1,-1)),(-10,(0,1,0,0,-1,0)),(-5,(0,1,0,0,-1,1)),(2,(1,-1,-1,-1,0,-1)),(2,(1,-1,-1,-1,0,0)),(-1,(1,-1,0,0,1,-1)),(-2,(1,-1,0,0,1,0)),(-1,(1,-1,0,0,1,1)),(2,(1,0,-1,-1,-1,-1)),(2,(1,0,-1,-1,-1,0)),(3,(1,0,-1,-1,0,-1)),(3,(1,0,-1,-1,0,0)),(1,(1,0,-1,0,0,-1)),(2,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(-6,(1,0,0,-1,0,-1)),(-6,(1,0,0,-1,0,0))]
def typedRow689 : LPoly := [(-5,(1,0,0,0,0,-1)),(-13,(1,0,0,0,0,0)),(-5,(1,0,0,0,0,1)),(3,(1,1,-1,-1,-1,-1)),(3,(1,1,-1,-1,-1,0)),(1,(1,1,-1,0,-1,-1)),(2,(1,1,-1,0,-1,0)),(1,(1,1,-1,0,-1,1)),(-3,(1,1,0,-1,-1,-1)),(-3,(1,1,0,-1,-1,0)),(-1,(1,1,0,0,-1,-1)),(-2,(1,1,0,0,-1,0)),(-1,(1,1,0,0,-1,1))]
def typedRow690 : LPoly := ((typedRow685++typedRow686)++(typedRow687++(typedRow688++typedRow689)))
def SixDet22RootTerm1Val : UPoly := [(2,typedRow663),(3,typedRow664),(4,typedRow665),(5,typedRow666),(6,typedRow667),(7,typedRow670),(8,typedRow674),(9,typedRow679),(10,typedRow684),(11,typedRow690)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22RootTerm1Eq : negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) SixDet22S1_0_2_3_4_5_6_7_8_9_10Val) = SixDet22RootTerm1Val := by decide +kernel

def typedRow691 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow692 : LPoly := [(-23,(0,0,0,0,0,0)),(1,(0,0,1,0,0,0))]
def typedRow693 : LPoly := [(-219,(0,0,0,0,0,0)),(19,(0,0,1,0,0,0))]
def typedRow694 : LPoly := [(-1,(-1,0,0,0,0,0)),(-1,(-1,0,0,1,0,0)),(-1,(0,-1,0,0,0,0)),(1,(0,-1,1,0,1,0)),(-1,(0,0,0,0,0,-1)),(-1124,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(144,(0,0,1,0,0,0)),(-1,(0,1,0,0,0,0)),(1,(0,1,1,0,0,0)),(-1,(1,0,0,-1,0,0)),(-1,(1,0,0,0,0,0))]
def typedRow695 : LPoly := [(-14,(-1,0,0,0,0,0)),(-11,(-1,0,0,1,0,0)),(1,(-1,0,1,0,0,0)),(1,(-1,0,1,1,0,0)),(-13,(0,-1,0,0,0,0)),(14,(0,-1,1,0,1,0)),(-15,(0,0,0,0,0,-1)),(-3390,(0,0,0,0,0,0)),(-15,(0,0,0,0,0,1)),(1,(0,0,1,0,0,-1)),(561,(0,0,1,0,0,0)),(1,(0,0,1,0,0,1)),(-1,(0,0,1,0,1,0)),(-13,(0,1,0,0,0,0)),(13,(0,1,1,0,0,0)),(-11,(1,0,0,-1,0,0)),(-14,(1,0,0,0,0,0)),(1,(1,0,1,-1,0,0)),(1,(1,0,1,0,0,0))]
def typedRow696 : LPoly := [(-1,(-1,-1,0,0,0,0)),(1,(-1,-1,1,1,1,0)),(-74,(-1,0,0,0,0,0)),(-46,(-1,0,0,1,0,0)),(-1,(-1,0,0,1,0,1)),(10,(-1,0,1,0,0,0)),(8,(-1,0,1,1,0,0)),(1,(-1,0,1,1,1,0)),(-1,(-1,1,0,1,0,0)),(1,(-1,1,1,1,0,0)),(-63,(0,-1,0,0,0,0)),(73,(0,-1,1,0,1,0)),(-1,(0,0,0,-1,0,0)),(-85,(0,0,0,0,0,-1)),(-6138,(0,0,0,0,0,0)),(-85,(0,0,0,0,0,1)),(-1,(0,0,0,1,0,0)),(11,(0,0,1,0,0,-1)),(1206,(0,0,1,0,0,0)),(11,(0,0,1,0,0,1))]
def typedRow697 : LPoly := [(-10,(0,0,1,0,1,0)),(-63,(0,1,0,0,0,0)),(63,(0,1,1,0,0,0)),(-1,(1,-1,0,-1,0,0)),(-1,(1,0,0,-1,0,-1)),(-46,(1,0,0,-1,0,0)),(-74,(1,0,0,0,0,0)),(8,(1,0,1,-1,0,0)),(10,(1,0,1,0,0,0)),(-1,(1,1,0,0,0,0)),(1,(1,1,1,0,0,0))]
def typedRow698 : LPoly := (typedRow696++typedRow697)
def typedRow699 : LPoly := [(-9,(-1,-1,0,0,0,0)),(1,(-1,-1,1,0,1,0)),(7,(-1,-1,1,1,1,0)),(-1,(-1,0,0,0,0,-1)),(-185,(-1,0,0,0,0,0)),(-1,(-1,0,0,0,0,1)),(-92,(-1,0,0,1,0,0)),(-8,(-1,0,0,1,0,1)),(33,(-1,0,1,0,0,0)),(23,(-1,0,1,1,0,0)),(1,(-1,0,1,1,0,1)),(6,(-1,0,1,1,1,0)),(-6,(-1,1,0,1,0,0)),(6,(-1,1,1,1,0,0)),(1,(0,-1,0,-1,0,0)),(-1,(0,-1,0,0,0,-1)),(-143,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,0,1)),(1,(0,-1,1,0,1,-1)),(176,(0,-1,1,0,1,0))]
def typedRow700 : LPoly := [(1,(0,-1,1,0,1,1)),(-7,(0,0,0,-1,0,0)),(-229,(0,0,0,0,0,-1)),(-6532,(0,0,0,0,0,0)),(-229,(0,0,0,0,0,1)),(-7,(0,0,0,1,0,0)),(1,(0,0,1,-1,0,0)),(42,(0,0,1,0,0,-1)),(1426,(0,0,1,0,0,0)),(42,(0,0,1,0,0,1)),(-34,(0,0,1,0,1,0)),(1,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(-1,(0,1,0,0,0,-1)),(-143,(0,1,0,0,0,0)),(-1,(0,1,0,0,0,1)),(1,(0,1,0,1,0,0)),(1,(0,1,1,0,0,-1)),(143,(0,1,1,0,0,0)),(1,(0,1,1,0,0,1))]
def typedRow701 : LPoly := [(-1,(0,1,1,1,0,0)),(-6,(1,-1,0,-1,0,0)),(1,(1,-1,1,0,1,0)),(-8,(1,0,0,-1,0,-1)),(-92,(1,0,0,-1,0,0)),(-1,(1,0,0,0,0,-1)),(-185,(1,0,0,0,0,0)),(-1,(1,0,0,0,0,1)),(1,(1,0,1,-1,0,-1)),(23,(1,0,1,-1,0,0)),(33,(1,0,1,0,0,0)),(-1,(1,0,1,0,1,0)),(-9,(1,1,0,0,0,0)),(9,(1,1,1,0,0,0))]
def typedRow702 : LPoly := (typedRow699++(typedRow700++typedRow701))
def typedRow703 : LPoly := [(-26,(-1,-1,0,0,0,0)),(6,(-1,-1,1,0,1,0)),(16,(-1,-1,1,1,1,0)),(1,(-1,-1,1,1,1,1)),(-7,(-1,0,0,0,0,-1)),(-223,(-1,0,0,0,0,0)),(-7,(-1,0,0,0,0,1)),(-91,(-1,0,0,1,0,0)),(-21,(-1,0,0,1,0,1)),(1,(-1,0,1,0,0,-1)),(42,(-1,0,1,0,0,0)),(1,(-1,0,1,0,0,1)),(29,(-1,0,1,1,0,0)),(5,(-1,0,1,1,0,1)),(12,(-1,0,1,1,1,0)),(1,(-1,0,1,1,1,1)),(-12,(-1,1,0,1,0,0)),(-1,(-1,1,0,1,0,1)),(12,(-1,1,1,1,0,0)),(1,(-1,1,1,1,0,1))]
def typedRow704 : LPoly := [(4,(0,-1,0,-1,0,0)),(-5,(0,-1,0,0,0,-1)),(-154,(0,-1,0,0,0,0)),(-5,(0,-1,0,0,0,1)),(7,(0,-1,1,0,1,-1)),(196,(0,-1,1,0,1,0)),(7,(0,-1,1,0,1,1)),(1,(0,-1,1,1,1,0)),(-1,(0,0,0,-1,0,-1)),(-16,(0,0,0,-1,0,0)),(-300,(0,0,0,0,0,-1)),(-3823,(0,0,0,0,0,0)),(-300,(0,0,0,0,0,1)),(-16,(0,0,0,1,0,0)),(-1,(0,0,0,1,0,1)),(4,(0,0,1,-1,0,0)),(67,(0,0,1,0,0,-1)),(872,(0,0,1,0,0,0)),(67,(0,0,1,0,0,1)),(-1,(0,0,1,0,1,-1))]
def typedRow705 : LPoly := [(-46,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(4,(0,0,1,1,0,0)),(-5,(0,0,1,1,1,0)),(-5,(0,1,0,0,0,-1)),(-154,(0,1,0,0,0,0)),(-5,(0,1,0,0,0,1)),(4,(0,1,0,1,0,0)),(5,(0,1,1,0,0,-1)),(154,(0,1,1,0,0,0)),(5,(0,1,1,0,0,1)),(-4,(0,1,1,1,0,0)),(-1,(1,-1,0,-1,0,-1)),(-12,(1,-1,0,-1,0,0)),(6,(1,-1,1,0,1,0)),(-21,(1,0,0,-1,0,-1)),(-91,(1,0,0,-1,0,0)),(-7,(1,0,0,0,0,-1)),(-223,(1,0,0,0,0,0)),(-7,(1,0,0,0,0,1))]
def typedRow706 : LPoly := [(5,(1,0,1,-1,0,-1)),(29,(1,0,1,-1,0,0)),(1,(1,0,1,0,0,-1)),(42,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(-6,(1,0,1,0,1,0)),(-26,(1,1,0,0,0,0)),(26,(1,1,1,0,0,0))]
def typedRow707 : LPoly := ((typedRow703++typedRow704)++(typedRow705++typedRow706))
def typedRow708 : LPoly := [(-1,(-1,-1,0,0,0,-1)),(-27,(-1,-1,0,0,0,0)),(-1,(-1,-1,0,0,0,1)),(9,(-1,-1,1,0,1,0)),(13,(-1,-1,1,1,1,0)),(4,(-1,-1,1,1,1,1)),(-14,(-1,0,0,0,0,-1)),(-117,(-1,0,0,0,0,0)),(-14,(-1,0,0,0,0,1)),(-42,(-1,0,0,1,0,0)),(-21,(-1,0,0,1,0,1)),(3,(-1,0,1,0,0,-1)),(18,(-1,0,1,0,0,0)),(3,(-1,0,1,0,0,1)),(16,(-1,0,1,1,0,0)),(7,(-1,0,1,1,0,1)),(9,(-1,0,1,1,1,0)),(3,(-1,0,1,1,1,1)),(-9,(-1,1,0,1,0,0)),(-3,(-1,1,0,1,0,1))]
def typedRow709 : LPoly := [(9,(-1,1,1,1,0,0)),(3,(-1,1,1,1,0,1)),(1,(0,-1,0,-1,0,-1)),(4,(0,-1,0,-1,0,0)),(-7,(0,-1,0,0,0,-1)),(-69,(0,-1,0,0,0,0)),(-7,(0,-1,0,0,0,1)),(13,(0,-1,1,0,1,-1)),(86,(0,-1,1,0,1,0)),(13,(0,-1,1,0,1,1)),(3,(0,-1,1,1,1,0)),(-4,(0,0,0,-1,0,-1)),(-13,(0,0,0,-1,0,0)),(-171,(0,0,0,0,0,-1)),(-1070,(0,0,0,0,0,0)),(-171,(0,0,0,0,0,1)),(-13,(0,0,0,1,0,0)),(-4,(0,0,0,1,0,1)),(1,(0,0,1,-1,0,-1)),(4,(0,0,1,-1,0,0))]
def typedRow710 : LPoly := [(41,(0,0,1,0,0,-1)),(239,(0,0,1,0,0,0)),(41,(0,0,1,0,0,1)),(-3,(0,0,1,0,1,-1)),(-21,(0,0,1,0,1,0)),(-3,(0,0,1,0,1,1)),(4,(0,0,1,1,0,0)),(1,(0,0,1,1,0,1)),(-7,(0,0,1,1,1,0)),(-1,(0,0,1,1,1,1)),(-7,(0,1,0,0,0,-1)),(-69,(0,1,0,0,0,0)),(-7,(0,1,0,0,0,1)),(4,(0,1,0,1,0,0)),(1,(0,1,0,1,0,1)),(7,(0,1,1,0,0,-1)),(69,(0,1,1,0,0,0)),(7,(0,1,1,0,0,1)),(-4,(0,1,1,1,0,0)),(-1,(0,1,1,1,0,1))]
def typedRow711 : LPoly := [(-3,(1,-1,0,-1,0,-1)),(-9,(1,-1,0,-1,0,0)),(9,(1,-1,1,0,1,0)),(-21,(1,0,0,-1,0,-1)),(-42,(1,0,0,-1,0,0)),(-14,(1,0,0,0,0,-1)),(-117,(1,0,0,0,0,0)),(-14,(1,0,0,0,0,1)),(7,(1,0,1,-1,0,-1)),(16,(1,0,1,-1,0,0)),(3,(1,0,1,0,0,-1)),(18,(1,0,1,0,0,0)),(3,(1,0,1,0,0,1)),(-9,(1,0,1,0,1,0)),(-1,(1,1,0,0,0,-1)),(-27,(1,1,0,0,0,0)),(-1,(1,1,0,0,0,1)),(1,(1,1,1,0,0,-1)),(27,(1,1,1,0,0,0)),(1,(1,1,1,0,0,1))]
def typedRow712 : LPoly := ((typedRow708++typedRow709)++(typedRow710++typedRow711))
def typedRow713 : LPoly := [(-2,(-1,-1,0,0,0,-1)),(-7,(-1,-1,0,0,0,0)),(-2,(-1,-1,0,0,0,1)),(1,(-1,-1,1,0,1,-1)),(2,(-1,-1,1,0,1,0)),(1,(-1,-1,1,0,1,1)),(3,(-1,-1,1,1,1,0)),(3,(-1,-1,1,1,1,1)),(-7,(-1,0,0,0,0,-1)),(-20,(-1,0,0,0,0,0)),(-7,(-1,0,0,0,0,1)),(-7,(-1,0,0,1,0,0)),(-7,(-1,0,0,1,0,1)),(1,(-1,0,1,0,0,-1)),(2,(-1,0,1,0,0,0)),(1,(-1,0,1,0,0,1)),(3,(-1,0,1,1,0,0)),(3,(-1,0,1,1,0,1)),(2,(-1,0,1,1,1,0)),(2,(-1,0,1,1,1,1))]
def typedRow714 : LPoly := [(-2,(-1,1,0,1,0,0)),(-2,(-1,1,0,1,0,1)),(2,(-1,1,1,1,0,0)),(2,(-1,1,1,1,0,1)),(1,(0,-1,0,-1,0,-1)),(1,(0,-1,0,-1,0,0)),(-2,(0,-1,0,0,0,-1)),(-9,(0,-1,0,0,0,0)),(-2,(0,-1,0,0,0,1)),(5,(0,-1,1,0,1,-1)),(10,(0,-1,1,0,1,0)),(5,(0,-1,1,0,1,1)),(1,(0,-1,1,1,1,0)),(1,(0,-1,1,1,1,1)),(-3,(0,0,0,-1,0,-1)),(-3,(0,0,0,-1,0,0)),(-30,(0,0,0,0,0,-1)),(-102,(0,0,0,0,0,0)),(-30,(0,0,0,0,0,1)),(-3,(0,0,0,1,0,0))]
def typedRow715 : LPoly := [(-3,(0,0,0,1,0,1)),(1,(0,0,1,-1,0,-1)),(1,(0,0,1,-1,0,0)),(7,(0,0,1,0,0,-1)),(20,(0,0,1,0,0,0)),(7,(0,0,1,0,0,1)),(-1,(0,0,1,0,1,-1)),(-2,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(1,(0,0,1,1,0,0)),(1,(0,0,1,1,0,1)),(-2,(0,0,1,1,1,0)),(-2,(0,0,1,1,1,1)),(-2,(0,1,0,0,0,-1)),(-9,(0,1,0,0,0,0)),(-2,(0,1,0,0,0,1)),(1,(0,1,0,1,0,0)),(1,(0,1,0,1,0,1)),(2,(0,1,1,0,0,-1)),(9,(0,1,1,0,0,0))]
def typedRow716 : LPoly := [(2,(0,1,1,0,0,1)),(-1,(0,1,1,1,0,0)),(-1,(0,1,1,1,0,1)),(-2,(1,-1,0,-1,0,-1)),(-2,(1,-1,0,-1,0,0)),(1,(1,-1,1,0,1,-1)),(2,(1,-1,1,0,1,0)),(1,(1,-1,1,0,1,1)),(-7,(1,0,0,-1,0,-1)),(-7,(1,0,0,-1,0,0)),(-7,(1,0,0,0,0,-1)),(-20,(1,0,0,0,0,0)),(-7,(1,0,0,0,0,1)),(3,(1,0,1,-1,0,-1)),(3,(1,0,1,-1,0,0)),(1,(1,0,1,0,0,-1)),(2,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(-1,(1,0,1,0,1,-1)),(-2,(1,0,1,0,1,0))]
def typedRow717 : LPoly := [(-1,(1,0,1,0,1,1)),(-2,(1,1,0,0,0,-1)),(-7,(1,1,0,0,0,0)),(-2,(1,1,0,0,0,1)),(2,(1,1,1,0,0,-1)),(7,(1,1,1,0,0,0)),(2,(1,1,1,0,0,1))]
def typedRow718 : LPoly := ((typedRow713++typedRow714)++(typedRow715++(typedRow716++typedRow717)))
def SixDet22RootTerm2Val : UPoly := [(2,typedRow691),(3,typedRow692),(4,typedRow693),(5,typedRow694),(6,typedRow695),(7,typedRow698),(8,typedRow702),(9,typedRow707),(10,typedRow712),(11,typedRow718)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22RootTerm2Eq : mulEntry (Entry.off (0, 0, 1, 0, 0, 0)) SixDet22S1_0_1_3_4_5_6_7_8_9_10Val = SixDet22RootTerm2Val := by decide +kernel

def typedRow719 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow720 : LPoly := [(-23,(0,0,0,0,0,0)),(1,(0,0,1,0,0,0))]
def typedRow721 : LPoly := [(-219,(0,0,0,0,0,0)),(19,(0,0,1,0,0,0))]
def typedRow722 : LPoly := [(-1,(-1,0,0,0,0,0)),(-1,(-1,0,0,1,0,0)),(-1,(0,-1,0,0,0,0)),(1,(0,-1,1,0,1,0)),(-1,(0,0,0,0,0,-1)),(-1124,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(144,(0,0,1,0,0,0)),(-1,(0,1,0,0,0,0)),(1,(0,1,1,0,0,0)),(-1,(1,0,0,-1,0,0)),(-1,(1,0,0,0,0,0))]
def typedRow723 : LPoly := [(-14,(-1,0,0,0,0,0)),(-11,(-1,0,0,1,0,0)),(1,(-1,0,1,0,0,0)),(1,(-1,0,1,1,0,0)),(-13,(0,-1,0,0,0,0)),(14,(0,-1,1,0,1,0)),(-15,(0,0,0,0,0,-1)),(-3390,(0,0,0,0,0,0)),(-15,(0,0,0,0,0,1)),(1,(0,0,1,0,0,-1)),(561,(0,0,1,0,0,0)),(1,(0,0,1,0,0,1)),(-1,(0,0,1,0,1,0)),(-13,(0,1,0,0,0,0)),(13,(0,1,1,0,0,0)),(-11,(1,0,0,-1,0,0)),(-14,(1,0,0,0,0,0)),(1,(1,0,1,-1,0,0)),(1,(1,0,1,0,0,0))]
def typedRow724 : LPoly := [(-1,(-1,-1,0,0,0,0)),(1,(-1,-1,1,1,1,0)),(-74,(-1,0,0,0,0,0)),(-46,(-1,0,0,1,0,0)),(-1,(-1,0,0,1,0,1)),(10,(-1,0,1,0,0,0)),(8,(-1,0,1,1,0,0)),(1,(-1,0,1,1,1,0)),(-1,(-1,1,0,1,0,0)),(1,(-1,1,1,1,0,0)),(-63,(0,-1,0,0,0,0)),(73,(0,-1,1,0,1,0)),(-1,(0,0,0,-1,0,0)),(-85,(0,0,0,0,0,-1)),(-6138,(0,0,0,0,0,0)),(-85,(0,0,0,0,0,1)),(-1,(0,0,0,1,0,0)),(11,(0,0,1,0,0,-1)),(1206,(0,0,1,0,0,0)),(11,(0,0,1,0,0,1))]
def typedRow725 : LPoly := [(-10,(0,0,1,0,1,0)),(-63,(0,1,0,0,0,0)),(63,(0,1,1,0,0,0)),(-1,(1,-1,0,-1,0,0)),(-1,(1,0,0,-1,0,-1)),(-46,(1,0,0,-1,0,0)),(-74,(1,0,0,0,0,0)),(8,(1,0,1,-1,0,0)),(10,(1,0,1,0,0,0)),(-1,(1,1,0,0,0,0)),(1,(1,1,1,0,0,0))]
def typedRow726 : LPoly := (typedRow724++typedRow725)
def typedRow727 : LPoly := [(-9,(-1,-1,0,0,0,0)),(1,(-1,-1,1,0,1,0)),(7,(-1,-1,1,1,1,0)),(-1,(-1,0,0,0,0,-1)),(-185,(-1,0,0,0,0,0)),(-1,(-1,0,0,0,0,1)),(-92,(-1,0,0,1,0,0)),(-8,(-1,0,0,1,0,1)),(33,(-1,0,1,0,0,0)),(23,(-1,0,1,1,0,0)),(1,(-1,0,1,1,0,1)),(6,(-1,0,1,1,1,0)),(-6,(-1,1,0,1,0,0)),(6,(-1,1,1,1,0,0)),(1,(0,-1,0,-1,0,0)),(-1,(0,-1,0,0,0,-1)),(-143,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,0,1)),(1,(0,-1,1,0,1,-1)),(176,(0,-1,1,0,1,0))]
def typedRow728 : LPoly := [(1,(0,-1,1,0,1,1)),(-7,(0,0,0,-1,0,0)),(-229,(0,0,0,0,0,-1)),(-6532,(0,0,0,0,0,0)),(-229,(0,0,0,0,0,1)),(-7,(0,0,0,1,0,0)),(1,(0,0,1,-1,0,0)),(42,(0,0,1,0,0,-1)),(1426,(0,0,1,0,0,0)),(42,(0,0,1,0,0,1)),(-34,(0,0,1,0,1,0)),(1,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(-1,(0,1,0,0,0,-1)),(-143,(0,1,0,0,0,0)),(-1,(0,1,0,0,0,1)),(1,(0,1,0,1,0,0)),(1,(0,1,1,0,0,-1)),(143,(0,1,1,0,0,0)),(1,(0,1,1,0,0,1))]
def typedRow729 : LPoly := [(-1,(0,1,1,1,0,0)),(-6,(1,-1,0,-1,0,0)),(1,(1,-1,1,0,1,0)),(-8,(1,0,0,-1,0,-1)),(-92,(1,0,0,-1,0,0)),(-1,(1,0,0,0,0,-1)),(-185,(1,0,0,0,0,0)),(-1,(1,0,0,0,0,1)),(1,(1,0,1,-1,0,-1)),(23,(1,0,1,-1,0,0)),(33,(1,0,1,0,0,0)),(-1,(1,0,1,0,1,0)),(-9,(1,1,0,0,0,0)),(9,(1,1,1,0,0,0))]
def typedRow730 : LPoly := (typedRow727++(typedRow728++typedRow729))
def typedRow731 : LPoly := [(-26,(-1,-1,0,0,0,0)),(6,(-1,-1,1,0,1,0)),(16,(-1,-1,1,1,1,0)),(1,(-1,-1,1,1,1,1)),(-7,(-1,0,0,0,0,-1)),(-223,(-1,0,0,0,0,0)),(-7,(-1,0,0,0,0,1)),(-91,(-1,0,0,1,0,0)),(-21,(-1,0,0,1,0,1)),(1,(-1,0,1,0,0,-1)),(42,(-1,0,1,0,0,0)),(1,(-1,0,1,0,0,1)),(29,(-1,0,1,1,0,0)),(5,(-1,0,1,1,0,1)),(12,(-1,0,1,1,1,0)),(1,(-1,0,1,1,1,1)),(-12,(-1,1,0,1,0,0)),(-1,(-1,1,0,1,0,1)),(12,(-1,1,1,1,0,0)),(1,(-1,1,1,1,0,1))]
def typedRow732 : LPoly := [(4,(0,-1,0,-1,0,0)),(-5,(0,-1,0,0,0,-1)),(-154,(0,-1,0,0,0,0)),(-5,(0,-1,0,0,0,1)),(7,(0,-1,1,0,1,-1)),(196,(0,-1,1,0,1,0)),(7,(0,-1,1,0,1,1)),(1,(0,-1,1,1,1,0)),(-1,(0,0,0,-1,0,-1)),(-16,(0,0,0,-1,0,0)),(-300,(0,0,0,0,0,-1)),(-3823,(0,0,0,0,0,0)),(-300,(0,0,0,0,0,1)),(-16,(0,0,0,1,0,0)),(-1,(0,0,0,1,0,1)),(4,(0,0,1,-1,0,0)),(67,(0,0,1,0,0,-1)),(872,(0,0,1,0,0,0)),(67,(0,0,1,0,0,1)),(-1,(0,0,1,0,1,-1))]
def typedRow733 : LPoly := [(-46,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(4,(0,0,1,1,0,0)),(-5,(0,0,1,1,1,0)),(-5,(0,1,0,0,0,-1)),(-154,(0,1,0,0,0,0)),(-5,(0,1,0,0,0,1)),(4,(0,1,0,1,0,0)),(5,(0,1,1,0,0,-1)),(154,(0,1,1,0,0,0)),(5,(0,1,1,0,0,1)),(-4,(0,1,1,1,0,0)),(-1,(1,-1,0,-1,0,-1)),(-12,(1,-1,0,-1,0,0)),(6,(1,-1,1,0,1,0)),(-21,(1,0,0,-1,0,-1)),(-91,(1,0,0,-1,0,0)),(-7,(1,0,0,0,0,-1)),(-223,(1,0,0,0,0,0)),(-7,(1,0,0,0,0,1))]
def typedRow734 : LPoly := [(5,(1,0,1,-1,0,-1)),(29,(1,0,1,-1,0,0)),(1,(1,0,1,0,0,-1)),(42,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(-6,(1,0,1,0,1,0)),(-26,(1,1,0,0,0,0)),(26,(1,1,1,0,0,0))]
def typedRow735 : LPoly := ((typedRow731++typedRow732)++(typedRow733++typedRow734))
def typedRow736 : LPoly := [(-1,(-1,-1,0,0,0,-1)),(-27,(-1,-1,0,0,0,0)),(-1,(-1,-1,0,0,0,1)),(9,(-1,-1,1,0,1,0)),(13,(-1,-1,1,1,1,0)),(4,(-1,-1,1,1,1,1)),(-14,(-1,0,0,0,0,-1)),(-117,(-1,0,0,0,0,0)),(-14,(-1,0,0,0,0,1)),(-42,(-1,0,0,1,0,0)),(-21,(-1,0,0,1,0,1)),(3,(-1,0,1,0,0,-1)),(18,(-1,0,1,0,0,0)),(3,(-1,0,1,0,0,1)),(16,(-1,0,1,1,0,0)),(7,(-1,0,1,1,0,1)),(9,(-1,0,1,1,1,0)),(3,(-1,0,1,1,1,1)),(-9,(-1,1,0,1,0,0)),(-3,(-1,1,0,1,0,1))]
def typedRow737 : LPoly := [(9,(-1,1,1,1,0,0)),(3,(-1,1,1,1,0,1)),(1,(0,-1,0,-1,0,-1)),(4,(0,-1,0,-1,0,0)),(-7,(0,-1,0,0,0,-1)),(-69,(0,-1,0,0,0,0)),(-7,(0,-1,0,0,0,1)),(13,(0,-1,1,0,1,-1)),(86,(0,-1,1,0,1,0)),(13,(0,-1,1,0,1,1)),(3,(0,-1,1,1,1,0)),(-4,(0,0,0,-1,0,-1)),(-13,(0,0,0,-1,0,0)),(-171,(0,0,0,0,0,-1)),(-1070,(0,0,0,0,0,0)),(-171,(0,0,0,0,0,1)),(-13,(0,0,0,1,0,0)),(-4,(0,0,0,1,0,1)),(1,(0,0,1,-1,0,-1)),(4,(0,0,1,-1,0,0))]
def typedRow738 : LPoly := [(41,(0,0,1,0,0,-1)),(239,(0,0,1,0,0,0)),(41,(0,0,1,0,0,1)),(-3,(0,0,1,0,1,-1)),(-21,(0,0,1,0,1,0)),(-3,(0,0,1,0,1,1)),(4,(0,0,1,1,0,0)),(1,(0,0,1,1,0,1)),(-7,(0,0,1,1,1,0)),(-1,(0,0,1,1,1,1)),(-7,(0,1,0,0,0,-1)),(-69,(0,1,0,0,0,0)),(-7,(0,1,0,0,0,1)),(4,(0,1,0,1,0,0)),(1,(0,1,0,1,0,1)),(7,(0,1,1,0,0,-1)),(69,(0,1,1,0,0,0)),(7,(0,1,1,0,0,1)),(-4,(0,1,1,1,0,0)),(-1,(0,1,1,1,0,1))]
def typedRow739 : LPoly := [(-3,(1,-1,0,-1,0,-1)),(-9,(1,-1,0,-1,0,0)),(9,(1,-1,1,0,1,0)),(-21,(1,0,0,-1,0,-1)),(-42,(1,0,0,-1,0,0)),(-14,(1,0,0,0,0,-1)),(-117,(1,0,0,0,0,0)),(-14,(1,0,0,0,0,1)),(7,(1,0,1,-1,0,-1)),(16,(1,0,1,-1,0,0)),(3,(1,0,1,0,0,-1)),(18,(1,0,1,0,0,0)),(3,(1,0,1,0,0,1)),(-9,(1,0,1,0,1,0)),(-1,(1,1,0,0,0,-1)),(-27,(1,1,0,0,0,0)),(-1,(1,1,0,0,0,1)),(1,(1,1,1,0,0,-1)),(27,(1,1,1,0,0,0)),(1,(1,1,1,0,0,1))]
def typedRow740 : LPoly := ((typedRow736++typedRow737)++(typedRow738++typedRow739))
def typedRow741 : LPoly := [(-2,(-1,-1,0,0,0,-1)),(-7,(-1,-1,0,0,0,0)),(-2,(-1,-1,0,0,0,1)),(1,(-1,-1,1,0,1,-1)),(2,(-1,-1,1,0,1,0)),(1,(-1,-1,1,0,1,1)),(3,(-1,-1,1,1,1,0)),(3,(-1,-1,1,1,1,1)),(-7,(-1,0,0,0,0,-1)),(-20,(-1,0,0,0,0,0)),(-7,(-1,0,0,0,0,1)),(-7,(-1,0,0,1,0,0)),(-7,(-1,0,0,1,0,1)),(1,(-1,0,1,0,0,-1)),(2,(-1,0,1,0,0,0)),(1,(-1,0,1,0,0,1)),(3,(-1,0,1,1,0,0)),(3,(-1,0,1,1,0,1)),(2,(-1,0,1,1,1,0)),(2,(-1,0,1,1,1,1))]
def typedRow742 : LPoly := [(-2,(-1,1,0,1,0,0)),(-2,(-1,1,0,1,0,1)),(2,(-1,1,1,1,0,0)),(2,(-1,1,1,1,0,1)),(1,(0,-1,0,-1,0,-1)),(1,(0,-1,0,-1,0,0)),(-2,(0,-1,0,0,0,-1)),(-9,(0,-1,0,0,0,0)),(-2,(0,-1,0,0,0,1)),(5,(0,-1,1,0,1,-1)),(10,(0,-1,1,0,1,0)),(5,(0,-1,1,0,1,1)),(1,(0,-1,1,1,1,0)),(1,(0,-1,1,1,1,1)),(-3,(0,0,0,-1,0,-1)),(-3,(0,0,0,-1,0,0)),(-30,(0,0,0,0,0,-1)),(-102,(0,0,0,0,0,0)),(-30,(0,0,0,0,0,1)),(-3,(0,0,0,1,0,0))]
def typedRow743 : LPoly := [(-3,(0,0,0,1,0,1)),(1,(0,0,1,-1,0,-1)),(1,(0,0,1,-1,0,0)),(7,(0,0,1,0,0,-1)),(20,(0,0,1,0,0,0)),(7,(0,0,1,0,0,1)),(-1,(0,0,1,0,1,-1)),(-2,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(1,(0,0,1,1,0,0)),(1,(0,0,1,1,0,1)),(-2,(0,0,1,1,1,0)),(-2,(0,0,1,1,1,1)),(-2,(0,1,0,0,0,-1)),(-9,(0,1,0,0,0,0)),(-2,(0,1,0,0,0,1)),(1,(0,1,0,1,0,0)),(1,(0,1,0,1,0,1)),(2,(0,1,1,0,0,-1)),(9,(0,1,1,0,0,0))]
def typedRow744 : LPoly := [(2,(0,1,1,0,0,1)),(-1,(0,1,1,1,0,0)),(-1,(0,1,1,1,0,1)),(-2,(1,-1,0,-1,0,-1)),(-2,(1,-1,0,-1,0,0)),(1,(1,-1,1,0,1,-1)),(2,(1,-1,1,0,1,0)),(1,(1,-1,1,0,1,1)),(-7,(1,0,0,-1,0,-1)),(-7,(1,0,0,-1,0,0)),(-7,(1,0,0,0,0,-1)),(-20,(1,0,0,0,0,0)),(-7,(1,0,0,0,0,1)),(3,(1,0,1,-1,0,-1)),(3,(1,0,1,-1,0,0)),(1,(1,0,1,0,0,-1)),(2,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(-1,(1,0,1,0,1,-1)),(-2,(1,0,1,0,1,0))]
def typedRow745 : LPoly := [(-1,(1,0,1,0,1,1)),(-2,(1,1,0,0,0,-1)),(-7,(1,1,0,0,0,0)),(-2,(1,1,0,0,0,1)),(2,(1,1,1,0,0,-1)),(7,(1,1,1,0,0,0)),(2,(1,1,1,0,0,1))]
def typedRow746 : LPoly := ((typedRow741++typedRow742)++(typedRow743++(typedRow744++typedRow745)))
def SixDet22RootSum2Val : UPoly := [(2,typedRow719),(3,typedRow720),(4,typedRow721),(5,typedRow722),(6,typedRow723),(7,typedRow726),(8,typedRow730),(9,typedRow735),(10,typedRow740),(11,typedRow746)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22RootSum2Eq : addUP SixDet22RootTerm2Val [] = SixDet22RootSum2Val := by decide +kernel

def typedRow747 : LPoly := [(-2,(0,0,0,0,0,0))]
def typedRow748 : LPoly := [(1,(0,0,-1,0,0,0)),(-46,(0,0,0,0,0,0)),(1,(0,0,1,0,0,0))]
def typedRow749 : LPoly := [(19,(0,0,-1,0,0,0)),(-438,(0,0,0,0,0,0)),(19,(0,0,1,0,0,0))]
def typedRow750 : LPoly := [(-2,(-1,0,0,0,0,0)),(-2,(-1,0,0,1,0,0)),(1,(0,-1,-1,0,0,0)),(-1,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,1,0)),(1,(0,-1,1,0,1,0)),(144,(0,0,-1,0,0,0)),(-2,(0,0,0,0,0,-1)),(-2247,(0,0,0,0,0,0)),(-2,(0,0,0,0,0,1)),(144,(0,0,1,0,0,0)),(1,(0,1,-1,0,-1,0)),(-1,(0,1,0,0,-1,0)),(-1,(0,1,0,0,0,0)),(1,(0,1,1,0,0,0)),(-2,(1,0,0,-1,0,0)),(-2,(1,0,0,0,0,0))]
def typedRow751 : LPoly := [(1,(-1,0,-1,0,0,0)),(1,(-1,0,-1,1,0,0)),(-28,(-1,0,0,0,0,0)),(-22,(-1,0,0,1,0,0)),(1,(-1,0,1,0,0,0)),(1,(-1,0,1,1,0,0)),(13,(0,-1,-1,0,0,0)),(-13,(0,-1,0,0,0,0)),(-14,(0,-1,0,0,1,0)),(14,(0,-1,1,0,1,0)),(-1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,0,-1)),(561,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(-30,(0,0,0,0,0,-1)),(-6766,(0,0,0,0,0,0)),(-30,(0,0,0,0,0,1)),(1,(0,0,1,0,0,-1)),(561,(0,0,1,0,0,0)),(1,(0,0,1,0,0,1))]
def typedRow752 : LPoly := [(-1,(0,0,1,0,1,0)),(14,(0,1,-1,0,-1,0)),(-14,(0,1,0,0,-1,0)),(-13,(0,1,0,0,0,0)),(13,(0,1,1,0,0,0)),(1,(1,0,-1,-1,0,0)),(1,(1,0,-1,0,0,0)),(-22,(1,0,0,-1,0,0)),(-28,(1,0,0,0,0,0)),(1,(1,0,1,-1,0,0)),(1,(1,0,1,0,0,0))]
def typedRow753 : LPoly := (typedRow751++typedRow752)
def typedRow754 : LPoly := [(1,(-1,-1,-1,0,0,0)),(-1,(-1,-1,0,0,0,0)),(-1,(-1,-1,0,1,1,0)),(1,(-1,-1,1,1,1,0)),(10,(-1,0,-1,0,0,0)),(8,(-1,0,-1,1,0,0)),(-147,(-1,0,0,0,0,0)),(-92,(-1,0,0,1,0,0)),(-2,(-1,0,0,1,0,1)),(10,(-1,0,1,0,0,0)),(8,(-1,0,1,1,0,0)),(1,(-1,0,1,1,1,0)),(-1,(-1,1,0,1,0,0)),(1,(-1,1,1,1,0,0)),(63,(0,-1,-1,0,0,0)),(-63,(0,-1,0,0,0,0)),(-73,(0,-1,0,0,1,0)),(73,(0,-1,1,0,1,0)),(-10,(0,0,-1,0,-1,0)),(11,(0,0,-1,0,0,-1))]
def typedRow755 : LPoly := [(1206,(0,0,-1,0,0,0)),(11,(0,0,-1,0,0,1)),(-2,(0,0,0,-1,0,0)),(-170,(0,0,0,0,0,-1)),(-12204,(0,0,0,0,0,0)),(-170,(0,0,0,0,0,1)),(-2,(0,0,0,1,0,0)),(11,(0,0,1,0,0,-1)),(1206,(0,0,1,0,0,0)),(11,(0,0,1,0,0,1)),(-10,(0,0,1,0,1,0)),(73,(0,1,-1,0,-1,0)),(-73,(0,1,0,0,-1,0)),(-63,(0,1,0,0,0,0)),(63,(0,1,1,0,0,0)),(1,(1,-1,-1,-1,0,0)),(-1,(1,-1,0,-1,0,0)),(1,(1,0,-1,-1,-1,0)),(8,(1,0,-1,-1,0,0)),(10,(1,0,-1,0,0,0))]
def typedRow756 : LPoly := [(-2,(1,0,0,-1,0,-1)),(-92,(1,0,0,-1,0,0)),(-147,(1,0,0,0,0,0)),(8,(1,0,1,-1,0,0)),(10,(1,0,1,0,0,0)),(1,(1,1,-1,-1,-1,0)),(-1,(1,1,0,-1,-1,0)),(-1,(1,1,0,0,0,0)),(1,(1,1,1,0,0,0))]
def typedRow757 : LPoly := (typedRow754++(typedRow755++typedRow756))
def typedRow758 : LPoly := [(9,(-1,-1,-1,0,0,0)),(-9,(-1,-1,0,0,0,0)),(-1,(-1,-1,0,0,1,0)),(-7,(-1,-1,0,1,1,0)),(1,(-1,-1,1,0,1,0)),(7,(-1,-1,1,1,1,0)),(-1,(-1,0,-1,0,-1,0)),(33,(-1,0,-1,0,0,0)),(23,(-1,0,-1,1,0,0)),(1,(-1,0,-1,1,0,1)),(-2,(-1,0,0,0,0,-1)),(-361,(-1,0,0,0,0,0)),(-2,(-1,0,0,0,0,1)),(-183,(-1,0,0,1,0,0)),(-16,(-1,0,0,1,0,1)),(33,(-1,0,1,0,0,0)),(23,(-1,0,1,1,0,0)),(1,(-1,0,1,1,0,1)),(6,(-1,0,1,1,1,0)),(1,(-1,1,-1,0,-1,0))]
def typedRow759 : LPoly := [(-1,(-1,1,0,0,-1,0)),(-6,(-1,1,0,1,0,0)),(6,(-1,1,1,1,0,0)),(-1,(0,-1,-1,-1,0,0)),(1,(0,-1,-1,0,0,-1)),(143,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1)),(1,(0,-1,0,-1,0,0)),(-1,(0,-1,0,0,0,-1)),(-143,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,0,1)),(-1,(0,-1,0,0,1,-1)),(-176,(0,-1,0,0,1,0)),(-1,(0,-1,0,0,1,1)),(1,(0,-1,1,0,1,-1)),(176,(0,-1,1,0,1,0)),(1,(0,-1,1,0,1,1)),(-1,(0,0,-1,-1,-1,0)),(1,(0,0,-1,-1,0,0)),(-34,(0,0,-1,0,-1,0))]
def typedRow760 : LPoly := [(42,(0,0,-1,0,0,-1)),(1426,(0,0,-1,0,0,0)),(42,(0,0,-1,0,0,1)),(1,(0,0,-1,1,0,0)),(-14,(0,0,0,-1,0,0)),(-457,(0,0,0,0,0,-1)),(-12895,(0,0,0,0,0,0)),(-457,(0,0,0,0,0,1)),(-14,(0,0,0,1,0,0)),(1,(0,0,1,-1,0,0)),(42,(0,0,1,0,0,-1)),(1426,(0,0,1,0,0,0)),(42,(0,0,1,0,0,1)),(-34,(0,0,1,0,1,0)),(1,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(1,(0,1,-1,0,-1,-1)),(176,(0,1,-1,0,-1,0)),(1,(0,1,-1,0,-1,1)),(-1,(0,1,0,0,-1,-1))]
def typedRow761 : LPoly := [(-176,(0,1,0,0,-1,0)),(-1,(0,1,0,0,-1,1)),(-1,(0,1,0,0,0,-1)),(-143,(0,1,0,0,0,0)),(-1,(0,1,0,0,0,1)),(1,(0,1,0,1,0,0)),(1,(0,1,1,0,0,-1)),(143,(0,1,1,0,0,0)),(1,(0,1,1,0,0,1)),(-1,(0,1,1,1,0,0)),(6,(1,-1,-1,-1,0,0)),(-6,(1,-1,0,-1,0,0)),(-1,(1,-1,0,0,1,0)),(1,(1,-1,1,0,1,0)),(6,(1,0,-1,-1,-1,0)),(1,(1,0,-1,-1,0,-1)),(23,(1,0,-1,-1,0,0)),(33,(1,0,-1,0,0,0)),(-16,(1,0,0,-1,0,-1)),(-183,(1,0,0,-1,0,0))]
def typedRow762 : LPoly := [(-2,(1,0,0,0,0,-1)),(-361,(1,0,0,0,0,0)),(-2,(1,0,0,0,0,1)),(1,(1,0,1,-1,0,-1)),(23,(1,0,1,-1,0,0)),(33,(1,0,1,0,0,0)),(-1,(1,0,1,0,1,0)),(7,(1,1,-1,-1,-1,0)),(1,(1,1,-1,0,-1,0)),(-7,(1,1,0,-1,-1,0)),(-1,(1,1,0,0,-1,0)),(-9,(1,1,0,0,0,0)),(9,(1,1,1,0,0,0))]
def typedRow763 : LPoly := ((typedRow758++typedRow759)++(typedRow760++(typedRow761++typedRow762)))
def typedRow764 : LPoly := [(26,(-1,-1,-1,0,0,0)),(-26,(-1,-1,0,0,0,0)),(-6,(-1,-1,0,0,1,0)),(-16,(-1,-1,0,1,1,0)),(-1,(-1,-1,0,1,1,1)),(6,(-1,-1,1,0,1,0)),(16,(-1,-1,1,1,1,0)),(1,(-1,-1,1,1,1,1)),(-6,(-1,0,-1,0,-1,0)),(1,(-1,0,-1,0,0,-1)),(42,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,0,1)),(29,(-1,0,-1,1,0,0)),(5,(-1,0,-1,1,0,1)),(-14,(-1,0,0,0,0,-1)),(-420,(-1,0,0,0,0,0)),(-14,(-1,0,0,0,0,1)),(-178,(-1,0,0,1,0,0)),(-42,(-1,0,0,1,0,1)),(1,(-1,0,1,0,0,-1))]
def typedRow765 : LPoly := [(42,(-1,0,1,0,0,0)),(1,(-1,0,1,0,0,1)),(29,(-1,0,1,1,0,0)),(5,(-1,0,1,1,0,1)),(12,(-1,0,1,1,1,0)),(1,(-1,0,1,1,1,1)),(6,(-1,1,-1,0,-1,0)),(-6,(-1,1,0,0,-1,0)),(-12,(-1,1,0,1,0,0)),(-1,(-1,1,0,1,0,1)),(12,(-1,1,1,1,0,0)),(1,(-1,1,1,1,0,1)),(-4,(0,-1,-1,-1,0,0)),(5,(0,-1,-1,0,0,-1)),(154,(0,-1,-1,0,0,0)),(5,(0,-1,-1,0,0,1)),(4,(0,-1,0,-1,0,0)),(-5,(0,-1,0,0,0,-1)),(-154,(0,-1,0,0,0,0)),(-5,(0,-1,0,0,0,1))]
def typedRow766 : LPoly := [(-7,(0,-1,0,0,1,-1)),(-196,(0,-1,0,0,1,0)),(-7,(0,-1,0,0,1,1)),(-1,(0,-1,0,1,1,0)),(7,(0,-1,1,0,1,-1)),(196,(0,-1,1,0,1,0)),(7,(0,-1,1,0,1,1)),(1,(0,-1,1,1,1,0)),(-5,(0,0,-1,-1,-1,0)),(4,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,-1,-1)),(-46,(0,0,-1,0,-1,0)),(-1,(0,0,-1,0,-1,1)),(67,(0,0,-1,0,0,-1)),(872,(0,0,-1,0,0,0)),(67,(0,0,-1,0,0,1)),(4,(0,0,-1,1,0,0)),(-2,(0,0,0,-1,0,-1)),(-31,(0,0,0,-1,0,0)),(-595,(0,0,0,0,0,-1))]
def typedRow767 : LPoly := [(-7465,(0,0,0,0,0,0)),(-595,(0,0,0,0,0,1)),(-31,(0,0,0,1,0,0)),(-2,(0,0,0,1,0,1)),(4,(0,0,1,-1,0,0)),(67,(0,0,1,0,0,-1)),(872,(0,0,1,0,0,0)),(67,(0,0,1,0,0,1)),(-1,(0,0,1,0,1,-1)),(-46,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(4,(0,0,1,1,0,0)),(-5,(0,0,1,1,1,0)),(1,(0,1,-1,-1,-1,0)),(7,(0,1,-1,0,-1,-1)),(196,(0,1,-1,0,-1,0)),(7,(0,1,-1,0,-1,1)),(-1,(0,1,0,-1,-1,0)),(-7,(0,1,0,0,-1,-1)),(-196,(0,1,0,0,-1,0))]
def typedRow768 : LPoly := [(-7,(0,1,0,0,-1,1)),(-5,(0,1,0,0,0,-1)),(-154,(0,1,0,0,0,0)),(-5,(0,1,0,0,0,1)),(4,(0,1,0,1,0,0)),(5,(0,1,1,0,0,-1)),(154,(0,1,1,0,0,0)),(5,(0,1,1,0,0,1)),(-4,(0,1,1,1,0,0)),(1,(1,-1,-1,-1,0,-1)),(12,(1,-1,-1,-1,0,0)),(-1,(1,-1,0,-1,0,-1)),(-12,(1,-1,0,-1,0,0)),(-6,(1,-1,0,0,1,0)),(6,(1,-1,1,0,1,0)),(1,(1,0,-1,-1,-1,-1)),(12,(1,0,-1,-1,-1,0)),(5,(1,0,-1,-1,0,-1)),(29,(1,0,-1,-1,0,0)),(1,(1,0,-1,0,0,-1))]
def typedRow769 : LPoly := [(42,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(-42,(1,0,0,-1,0,-1)),(-178,(1,0,0,-1,0,0)),(-14,(1,0,0,0,0,-1)),(-420,(1,0,0,0,0,0)),(-14,(1,0,0,0,0,1)),(5,(1,0,1,-1,0,-1)),(29,(1,0,1,-1,0,0)),(1,(1,0,1,0,0,-1)),(42,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(-6,(1,0,1,0,1,0)),(1,(1,1,-1,-1,-1,-1)),(16,(1,1,-1,-1,-1,0)),(6,(1,1,-1,0,-1,0)),(-1,(1,1,0,-1,-1,-1)),(-16,(1,1,0,-1,-1,0)),(-6,(1,1,0,0,-1,0)),(-26,(1,1,0,0,0,0))]
def typedRow770 : LPoly := [(26,(1,1,1,0,0,0))]
def typedRow771 : LPoly := ((typedRow764++(typedRow765++typedRow766))++((typedRow767++typedRow768)++(typedRow769++typedRow770)))
def typedRow772 : LPoly := [(1,(-1,-1,-1,0,0,-1)),(27,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,0,0,1)),(-1,(-1,-1,0,0,0,-1)),(-27,(-1,-1,0,0,0,0)),(-1,(-1,-1,0,0,0,1)),(-9,(-1,-1,0,0,1,0)),(-13,(-1,-1,0,1,1,0)),(-4,(-1,-1,0,1,1,1)),(9,(-1,-1,1,0,1,0)),(13,(-1,-1,1,1,1,0)),(4,(-1,-1,1,1,1,1)),(-9,(-1,0,-1,0,-1,0)),(3,(-1,0,-1,0,0,-1)),(18,(-1,0,-1,0,0,0)),(3,(-1,0,-1,0,0,1)),(16,(-1,0,-1,1,0,0)),(7,(-1,0,-1,1,0,1)),(-27,(-1,0,0,0,0,-1)),(-207,(-1,0,0,0,0,0))]
def typedRow773 : LPoly := [(-27,(-1,0,0,0,0,1)),(-80,(-1,0,0,1,0,0)),(-41,(-1,0,0,1,0,1)),(3,(-1,0,1,0,0,-1)),(18,(-1,0,1,0,0,0)),(3,(-1,0,1,0,0,1)),(16,(-1,0,1,1,0,0)),(7,(-1,0,1,1,0,1)),(9,(-1,0,1,1,1,0)),(3,(-1,0,1,1,1,1)),(9,(-1,1,-1,0,-1,0)),(-9,(-1,1,0,0,-1,0)),(-9,(-1,1,0,1,0,0)),(-3,(-1,1,0,1,0,1)),(9,(-1,1,1,1,0,0)),(3,(-1,1,1,1,0,1)),(-1,(0,-1,-1,-1,0,-1)),(-4,(0,-1,-1,-1,0,0)),(7,(0,-1,-1,0,0,-1)),(69,(0,-1,-1,0,0,0))]
def typedRow774 : LPoly := [(7,(0,-1,-1,0,0,1)),(1,(0,-1,0,-1,0,-1)),(4,(0,-1,0,-1,0,0)),(-7,(0,-1,0,0,0,-1)),(-69,(0,-1,0,0,0,0)),(-7,(0,-1,0,0,0,1)),(-13,(0,-1,0,0,1,-1)),(-86,(0,-1,0,0,1,0)),(-13,(0,-1,0,0,1,1)),(-3,(0,-1,0,1,1,0)),(13,(0,-1,1,0,1,-1)),(86,(0,-1,1,0,1,0)),(13,(0,-1,1,0,1,1)),(3,(0,-1,1,1,1,0)),(-1,(0,0,-1,-1,-1,-1)),(-7,(0,0,-1,-1,-1,0)),(1,(0,0,-1,-1,0,-1)),(4,(0,0,-1,-1,0,0)),(-3,(0,0,-1,0,-1,-1)),(-21,(0,0,-1,0,-1,0))]
def typedRow775 : LPoly := [(-3,(0,0,-1,0,-1,1)),(41,(0,0,-1,0,0,-1)),(239,(0,0,-1,0,0,0)),(41,(0,0,-1,0,0,1)),(4,(0,0,-1,1,0,0)),(1,(0,0,-1,1,0,1)),(-8,(0,0,0,-1,0,-1)),(-23,(0,0,0,-1,0,0)),(-336,(0,0,0,0,0,-1)),(-2063,(0,0,0,0,0,0)),(-336,(0,0,0,0,0,1)),(-23,(0,0,0,1,0,0)),(-8,(0,0,0,1,0,1)),(1,(0,0,1,-1,0,-1)),(4,(0,0,1,-1,0,0)),(41,(0,0,1,0,0,-1)),(239,(0,0,1,0,0,0)),(41,(0,0,1,0,0,1)),(-3,(0,0,1,0,1,-1)),(-21,(0,0,1,0,1,0))]
def typedRow776 : LPoly := [(-3,(0,0,1,0,1,1)),(4,(0,0,1,1,0,0)),(1,(0,0,1,1,0,1)),(-7,(0,0,1,1,1,0)),(-1,(0,0,1,1,1,1)),(3,(0,1,-1,-1,-1,0)),(13,(0,1,-1,0,-1,-1)),(86,(0,1,-1,0,-1,0)),(13,(0,1,-1,0,-1,1)),(-3,(0,1,0,-1,-1,0)),(-13,(0,1,0,0,-1,-1)),(-86,(0,1,0,0,-1,0)),(-13,(0,1,0,0,-1,1)),(-7,(0,1,0,0,0,-1)),(-69,(0,1,0,0,0,0)),(-7,(0,1,0,0,0,1)),(4,(0,1,0,1,0,0)),(1,(0,1,0,1,0,1)),(7,(0,1,1,0,0,-1)),(69,(0,1,1,0,0,0))]
def typedRow777 : LPoly := [(7,(0,1,1,0,0,1)),(-4,(0,1,1,1,0,0)),(-1,(0,1,1,1,0,1)),(3,(1,-1,-1,-1,0,-1)),(9,(1,-1,-1,-1,0,0)),(-3,(1,-1,0,-1,0,-1)),(-9,(1,-1,0,-1,0,0)),(-9,(1,-1,0,0,1,0)),(9,(1,-1,1,0,1,0)),(3,(1,0,-1,-1,-1,-1)),(9,(1,0,-1,-1,-1,0)),(7,(1,0,-1,-1,0,-1)),(16,(1,0,-1,-1,0,0)),(3,(1,0,-1,0,0,-1)),(18,(1,0,-1,0,0,0)),(3,(1,0,-1,0,0,1)),(-41,(1,0,0,-1,0,-1)),(-80,(1,0,0,-1,0,0)),(-27,(1,0,0,0,0,-1)),(-207,(1,0,0,0,0,0))]
def typedRow778 : LPoly := [(-27,(1,0,0,0,0,1)),(7,(1,0,1,-1,0,-1)),(16,(1,0,1,-1,0,0)),(3,(1,0,1,0,0,-1)),(18,(1,0,1,0,0,0)),(3,(1,0,1,0,0,1)),(-9,(1,0,1,0,1,0)),(4,(1,1,-1,-1,-1,-1)),(13,(1,1,-1,-1,-1,0)),(9,(1,1,-1,0,-1,0)),(-4,(1,1,0,-1,-1,-1)),(-13,(1,1,0,-1,-1,0)),(-9,(1,1,0,0,-1,0)),(-1,(1,1,0,0,0,-1)),(-27,(1,1,0,0,0,0)),(-1,(1,1,0,0,0,1)),(1,(1,1,1,0,0,-1)),(27,(1,1,1,0,0,0)),(1,(1,1,1,0,0,1))]
def typedRow779 : LPoly := ((typedRow772++(typedRow773++typedRow774))++((typedRow775++typedRow776)++(typedRow777++typedRow778)))
def typedRow780 : LPoly := [(2,(-1,-1,-1,0,0,-1)),(7,(-1,-1,-1,0,0,0)),(2,(-1,-1,-1,0,0,1)),(-2,(-1,-1,0,0,0,-1)),(-7,(-1,-1,0,0,0,0)),(-2,(-1,-1,0,0,0,1)),(-1,(-1,-1,0,0,1,-1)),(-2,(-1,-1,0,0,1,0)),(-1,(-1,-1,0,0,1,1)),(-3,(-1,-1,0,1,1,0)),(-3,(-1,-1,0,1,1,1)),(1,(-1,-1,1,0,1,-1)),(2,(-1,-1,1,0,1,0)),(1,(-1,-1,1,0,1,1)),(3,(-1,-1,1,1,1,0)),(3,(-1,-1,1,1,1,1)),(-1,(-1,0,-1,0,-1,-1)),(-2,(-1,0,-1,0,-1,0)),(-1,(-1,0,-1,0,-1,1)),(1,(-1,0,-1,0,0,-1))]
def typedRow781 : LPoly := [(2,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,0,1)),(3,(-1,0,-1,1,0,0)),(3,(-1,0,-1,1,0,1)),(-12,(-1,0,0,0,0,-1)),(-33,(-1,0,0,0,0,0)),(-12,(-1,0,0,0,0,1)),(-13,(-1,0,0,1,0,0)),(-13,(-1,0,0,1,0,1)),(1,(-1,0,1,0,0,-1)),(2,(-1,0,1,0,0,0)),(1,(-1,0,1,0,0,1)),(3,(-1,0,1,1,0,0)),(3,(-1,0,1,1,0,1)),(2,(-1,0,1,1,1,0)),(2,(-1,0,1,1,1,1)),(1,(-1,1,-1,0,-1,-1)),(2,(-1,1,-1,0,-1,0)),(1,(-1,1,-1,0,-1,1)),(-1,(-1,1,0,0,-1,-1))]
def typedRow782 : LPoly := [(-2,(-1,1,0,0,-1,0)),(-1,(-1,1,0,0,-1,1)),(-2,(-1,1,0,1,0,0)),(-2,(-1,1,0,1,0,1)),(2,(-1,1,1,1,0,0)),(2,(-1,1,1,1,0,1)),(-1,(0,-1,-1,-1,0,-1)),(-1,(0,-1,-1,-1,0,0)),(2,(0,-1,-1,0,0,-1)),(9,(0,-1,-1,0,0,0)),(2,(0,-1,-1,0,0,1)),(1,(0,-1,0,-1,0,-1)),(1,(0,-1,0,-1,0,0)),(-2,(0,-1,0,0,0,-1)),(-9,(0,-1,0,0,0,0)),(-2,(0,-1,0,0,0,1)),(-5,(0,-1,0,0,1,-1)),(-10,(0,-1,0,0,1,0)),(-5,(0,-1,0,0,1,1)),(-1,(0,-1,0,1,1,0))]
def typedRow783 : LPoly := [(-1,(0,-1,0,1,1,1)),(5,(0,-1,1,0,1,-1)),(10,(0,-1,1,0,1,0)),(5,(0,-1,1,0,1,1)),(1,(0,-1,1,1,1,0)),(1,(0,-1,1,1,1,1)),(-2,(0,0,-1,-1,-1,-1)),(-2,(0,0,-1,-1,-1,0)),(1,(0,0,-1,-1,0,-1)),(1,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,-1,-1)),(-2,(0,0,-1,0,-1,0)),(-1,(0,0,-1,0,-1,1)),(7,(0,0,-1,0,0,-1)),(20,(0,0,-1,0,0,0)),(7,(0,0,-1,0,0,1)),(1,(0,0,-1,1,0,0)),(1,(0,0,-1,1,0,1)),(-5,(0,0,0,-1,0,-1)),(-5,(0,0,0,-1,0,0))]
def typedRow784 : LPoly := [(-60,(0,0,0,0,0,-1)),(-194,(0,0,0,0,0,0)),(-60,(0,0,0,0,0,1)),(-5,(0,0,0,1,0,0)),(-5,(0,0,0,1,0,1)),(1,(0,0,1,-1,0,-1)),(1,(0,0,1,-1,0,0)),(7,(0,0,1,0,0,-1)),(20,(0,0,1,0,0,0)),(7,(0,0,1,0,0,1)),(-1,(0,0,1,0,1,-1)),(-2,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(1,(0,0,1,1,0,0)),(1,(0,0,1,1,0,1)),(-2,(0,0,1,1,1,0)),(-2,(0,0,1,1,1,1)),(1,(0,1,-1,-1,-1,-1)),(1,(0,1,-1,-1,-1,0)),(5,(0,1,-1,0,-1,-1))]
def typedRow785 : LPoly := [(10,(0,1,-1,0,-1,0)),(5,(0,1,-1,0,-1,1)),(-1,(0,1,0,-1,-1,-1)),(-1,(0,1,0,-1,-1,0)),(-5,(0,1,0,0,-1,-1)),(-10,(0,1,0,0,-1,0)),(-5,(0,1,0,0,-1,1)),(-2,(0,1,0,0,0,-1)),(-9,(0,1,0,0,0,0)),(-2,(0,1,0,0,0,1)),(1,(0,1,0,1,0,0)),(1,(0,1,0,1,0,1)),(2,(0,1,1,0,0,-1)),(9,(0,1,1,0,0,0)),(2,(0,1,1,0,0,1)),(-1,(0,1,1,1,0,0)),(-1,(0,1,1,1,0,1)),(2,(1,-1,-1,-1,0,-1)),(2,(1,-1,-1,-1,0,0)),(-2,(1,-1,0,-1,0,-1))]
def typedRow786 : LPoly := [(-2,(1,-1,0,-1,0,0)),(-1,(1,-1,0,0,1,-1)),(-2,(1,-1,0,0,1,0)),(-1,(1,-1,0,0,1,1)),(1,(1,-1,1,0,1,-1)),(2,(1,-1,1,0,1,0)),(1,(1,-1,1,0,1,1)),(2,(1,0,-1,-1,-1,-1)),(2,(1,0,-1,-1,-1,0)),(3,(1,0,-1,-1,0,-1)),(3,(1,0,-1,-1,0,0)),(1,(1,0,-1,0,0,-1)),(2,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(-13,(1,0,0,-1,0,-1)),(-13,(1,0,0,-1,0,0)),(-12,(1,0,0,0,0,-1)),(-33,(1,0,0,0,0,0)),(-12,(1,0,0,0,0,1)),(3,(1,0,1,-1,0,-1))]
def typedRow787 : LPoly := [(3,(1,0,1,-1,0,0)),(1,(1,0,1,0,0,-1)),(2,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(-1,(1,0,1,0,1,-1)),(-2,(1,0,1,0,1,0)),(-1,(1,0,1,0,1,1)),(3,(1,1,-1,-1,-1,-1)),(3,(1,1,-1,-1,-1,0)),(1,(1,1,-1,0,-1,-1)),(2,(1,1,-1,0,-1,0)),(1,(1,1,-1,0,-1,1)),(-3,(1,1,0,-1,-1,-1)),(-3,(1,1,0,-1,-1,0)),(-1,(1,1,0,0,-1,-1)),(-2,(1,1,0,0,-1,0)),(-1,(1,1,0,0,-1,1)),(-2,(1,1,0,0,0,-1)),(-7,(1,1,0,0,0,0)),(-2,(1,1,0,0,0,1))]
def typedRow788 : LPoly := [(2,(1,1,1,0,0,-1)),(7,(1,1,1,0,0,0)),(2,(1,1,1,0,0,1))]
def typedRow789 : LPoly := (((typedRow780++typedRow781)++(typedRow782++typedRow783))++((typedRow784++typedRow785)++(typedRow786++(typedRow787++typedRow788))))
def SixDet22RootSum1Val : UPoly := [(2,typedRow747),(3,typedRow748),(4,typedRow749),(5,typedRow750),(6,typedRow753),(7,typedRow757),(8,typedRow763),(9,typedRow771),(10,typedRow779),(11,typedRow789)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22RootSum1Eq : addUP SixDet22RootTerm1Val SixDet22RootSum2Val = SixDet22RootSum1Val := by decide +kernel

def typedRow790 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow791 : LPoly := [(28,(0,0,0,0,0,0))]
def typedRow792 : LPoly := [(335,(0,0,0,0,0,0))]
def typedRow793 : LPoly := [(1,(-1,0,0,0,0,0)),(1,(-1,0,0,1,0,0)),(1,(0,-1,0,0,0,0)),(1,(0,-1,0,0,1,0)),(1,(0,0,-1,0,0,0)),(1,(0,0,0,0,0,-1)),(2246,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,-1,0)),(1,(0,1,0,0,0,0)),(1,(1,0,0,-1,0,0)),(1,(1,0,0,0,0,0))]
def typedRow794 : LPoly := [(19,(-1,0,0,0,0,0)),(16,(-1,0,0,1,0,0)),(17,(0,-1,0,0,0,0)),(18,(0,-1,0,0,1,0)),(19,(0,0,-1,0,0,0)),(20,(0,0,0,0,0,-1)),(9298,(0,0,0,0,0,0)),(20,(0,0,0,0,0,1)),(19,(0,0,1,0,0,0)),(18,(0,1,0,0,-1,0)),(17,(0,1,0,0,0,0)),(16,(1,0,0,-1,0,0)),(19,(1,0,0,0,0,0))]
def typedRow795 : LPoly := [(1,(-1,-1,0,0,0,0)),(1,(-1,-1,0,1,1,0)),(145,(-1,0,0,0,0,0)),(103,(-1,0,0,1,0,0)),(1,(-1,0,0,1,0,1)),(1,(-1,1,0,1,0,0)),(1,(0,-1,-1,0,0,0)),(117,(0,-1,0,0,0,0)),(131,(0,-1,0,0,1,0)),(1,(0,-1,1,0,1,0)),(144,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,0)),(161,(0,0,0,0,0,-1)),(24684,(0,0,0,0,0,0)),(161,(0,0,0,0,0,1)),(1,(0,0,0,0,1,0)),(1,(0,0,0,1,0,0)),(144,(0,0,1,0,0,0)),(1,(0,1,-1,0,-1,0))]
def typedRow796 : LPoly := [(131,(0,1,0,0,-1,0)),(117,(0,1,0,0,0,0)),(1,(0,1,1,0,0,0)),(1,(1,-1,0,-1,0,0)),(1,(1,0,0,-1,0,-1)),(103,(1,0,0,-1,0,0)),(145,(1,0,0,0,0,0)),(1,(1,1,0,-1,-1,0)),(1,(1,1,0,0,0,0))]
def typedRow797 : LPoly := (typedRow795++typedRow796)
def typedRow798 : LPoly := [(13,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,1,0)),(11,(-1,-1,0,1,1,0)),(1,(-1,0,-1,0,0,0)),(1,(-1,0,-1,1,0,0)),(1,(-1,0,0,0,0,-1)),(572,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1)),(344,(-1,0,0,1,0,0)),(13,(-1,0,0,1,0,1)),(-1,(-1,0,0,1,1,0)),(1,(-1,0,1,0,0,0)),(1,(-1,0,1,1,0,0)),(1,(-1,1,0,0,-1,0)),(10,(-1,1,0,1,0,0)),(13,(0,-1,-1,0,0,0)),(-1,(0,-1,0,-1,0,0)),(1,(0,-1,0,0,0,-1)),(421,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1))]
def typedRow799 : LPoly := [(1,(0,-1,0,0,1,-1)),(497,(0,-1,0,0,1,0)),(1,(0,-1,0,0,1,1)),(14,(0,-1,1,0,1,0)),(-1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,0,-1)),(561,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(12,(0,0,0,-1,0,0)),(12,(0,0,0,0,-1,0)),(673,(0,0,0,0,0,-1)),(42253,(0,0,0,0,0,0)),(673,(0,0,0,0,0,1)),(12,(0,0,0,0,1,0)),(12,(0,0,0,1,0,0)),(1,(0,0,1,0,0,-1)),(561,(0,0,1,0,0,0)),(1,(0,0,1,0,0,1)),(-1,(0,0,1,0,1,0)),(14,(0,1,-1,0,-1,0))]
def typedRow800 : LPoly := [(1,(0,1,0,0,-1,-1)),(497,(0,1,0,0,-1,0)),(1,(0,1,0,0,-1,1)),(1,(0,1,0,0,0,-1)),(421,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(-1,(0,1,0,1,0,0)),(13,(0,1,1,0,0,0)),(10,(1,-1,0,-1,0,0)),(1,(1,-1,0,0,1,0)),(1,(1,0,-1,-1,0,0)),(1,(1,0,-1,0,0,0)),(-1,(1,0,0,-1,-1,0)),(13,(1,0,0,-1,0,-1)),(344,(1,0,0,-1,0,0)),(1,(1,0,0,0,0,-1)),(572,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1)),(1,(1,0,1,-1,0,0)),(1,(1,0,1,0,0,0))]
def typedRow801 : LPoly := [(11,(1,1,0,-1,-1,0)),(1,(1,1,0,0,-1,0)),(13,(1,1,0,0,0,0))]
def typedRow802 : LPoly := ((typedRow798++typedRow799)++(typedRow800++typedRow801))
def typedRow803 : LPoly := [(1,(-1,-1,-1,0,0,0)),(64,(-1,-1,0,0,0,0)),(10,(-1,-1,0,0,1,0)),(46,(-1,-1,0,1,1,0)),(1,(-1,-1,0,1,1,1)),(1,(-1,-1,1,1,1,0)),(10,(-1,0,-1,0,0,0)),(8,(-1,0,-1,1,0,0)),(1,(-1,0,0,0,-1,0)),(12,(-1,0,0,0,0,-1)),(1250,(-1,0,0,0,0,0)),(12,(-1,0,0,0,0,1)),(640,(-1,0,0,1,0,0)),(63,(-1,0,0,1,0,1)),(-7,(-1,0,0,1,1,0)),(10,(-1,0,1,0,0,0)),(8,(-1,0,1,1,0,0)),(1,(-1,0,1,1,1,0)),(10,(-1,1,0,0,-1,0)),(38,(-1,1,0,1,0,0))]
def typedRow804 : LPoly := [(1,(-1,1,0,1,0,1)),(1,(-1,1,1,1,0,0)),(63,(0,-1,-1,0,0,0)),(-8,(0,-1,0,-1,0,0)),(9,(0,-1,0,0,0,-1)),(851,(0,-1,0,0,0,0)),(9,(0,-1,0,0,0,1)),(11,(0,-1,0,0,1,-1)),(1055,(0,-1,0,0,1,0)),(11,(0,-1,0,0,1,1)),(1,(0,-1,0,1,1,0)),(73,(0,-1,1,0,1,0)),(-10,(0,0,-1,0,-1,0)),(11,(0,0,-1,0,0,-1)),(1206,(0,0,-1,0,0,0)),(11,(0,0,-1,0,0,1)),(1,(0,0,0,-1,-1,0)),(1,(0,0,0,-1,0,-1)),(53,(0,0,0,-1,0,0)),(54,(0,0,0,0,-1,0))]
def typedRow805 : LPoly := [(1569,(0,0,0,0,0,-1)),(45700,(0,0,0,0,0,0)),(1569,(0,0,0,0,0,1)),(54,(0,0,0,0,1,0)),(53,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(1,(0,0,0,1,1,0)),(11,(0,0,1,0,0,-1)),(1206,(0,0,1,0,0,0)),(11,(0,0,1,0,0,1)),(-10,(0,0,1,0,1,0)),(73,(0,1,-1,0,-1,0)),(1,(0,1,0,-1,-1,0)),(11,(0,1,0,0,-1,-1)),(1055,(0,1,0,0,-1,0)),(11,(0,1,0,0,-1,1)),(9,(0,1,0,0,0,-1)),(851,(0,1,0,0,0,0)),(9,(0,1,0,0,0,1)),(-8,(0,1,0,1,0,0))]
def typedRow806 : LPoly := [(63,(0,1,1,0,0,0)),(1,(1,-1,-1,-1,0,0)),(1,(1,-1,0,-1,0,-1)),(38,(1,-1,0,-1,0,0)),(10,(1,-1,0,0,1,0)),(1,(1,0,-1,-1,-1,0)),(8,(1,0,-1,-1,0,0)),(10,(1,0,-1,0,0,0)),(-7,(1,0,0,-1,-1,0)),(63,(1,0,0,-1,0,-1)),(640,(1,0,0,-1,0,0)),(12,(1,0,0,0,0,-1)),(1250,(1,0,0,0,0,0)),(12,(1,0,0,0,0,1)),(1,(1,0,0,0,1,0)),(8,(1,0,1,-1,0,0)),(10,(1,0,1,0,0,0)),(1,(1,1,-1,-1,-1,0)),(1,(1,1,0,-1,-1,-1)),(46,(1,1,0,-1,-1,0))]
def typedRow807 : LPoly := [(10,(1,1,0,0,-1,0)),(64,(1,1,0,0,0,0)),(1,(1,1,1,0,0,0))]
def typedRow808 : LPoly := ((typedRow803++typedRow804)++(typedRow805++(typedRow806++typedRow807)))
def typedRow809 : LPoly := [(9,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,0,0,-1)),(149,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,0,1)),(36,(-1,-1,0,0,1,0)),(91,(-1,-1,0,1,1,0)),(8,(-1,-1,0,1,1,1)),(1,(-1,-1,1,0,1,0)),(7,(-1,-1,1,1,1,0)),(-1,(-1,0,-1,0,-1,0)),(33,(-1,0,-1,0,0,0)),(23,(-1,0,-1,1,0,0)),(1,(-1,0,-1,1,0,1)),(8,(-1,0,0,0,-1,0)),(50,(-1,0,0,0,0,-1)),(1504,(-1,0,0,0,0,0)),(50,(-1,0,0,0,0,1)),(663,(-1,0,0,1,0,0)),(142,(-1,0,0,1,0,1)),(-17,(-1,0,0,1,1,0))]
def typedRow810 : LPoly := [(-1,(-1,0,0,1,1,1)),(33,(-1,0,1,0,0,0)),(23,(-1,0,1,1,0,0)),(1,(-1,0,1,1,0,1)),(6,(-1,0,1,1,1,0)),(1,(-1,1,-1,0,-1,0)),(36,(-1,1,0,0,-1,0)),(68,(-1,1,0,1,0,0)),(7,(-1,1,0,1,0,1)),(6,(-1,1,1,1,0,0)),(-1,(0,-1,-1,-1,0,0)),(1,(0,-1,-1,0,0,-1)),(143,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1)),(-1,(0,-1,0,-1,0,-1)),(-22,(0,-1,0,-1,0,0)),(29,(0,-1,0,0,0,-1)),(963,(0,-1,0,0,0,0)),(29,(0,-1,0,0,0,1)),(43,(0,-1,0,0,1,-1))]
def typedRow811 : LPoly := [(1247,(0,-1,0,0,1,0)),(43,(0,-1,0,0,1,1)),(7,(0,-1,0,1,1,0)),(1,(0,-1,1,0,1,-1)),(176,(0,-1,1,0,1,0)),(1,(0,-1,1,0,1,1)),(-1,(0,0,-1,-1,-1,0)),(1,(0,0,-1,-1,0,0)),(-34,(0,0,-1,0,-1,0)),(42,(0,0,-1,0,0,-1)),(1426,(0,0,-1,0,0,0)),(42,(0,0,-1,0,0,1)),(1,(0,0,-1,1,0,0)),(6,(0,0,0,-1,-1,0)),(9,(0,0,0,-1,0,-1)),(107,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,-1)),(114,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1)),(2031,(0,0,0,0,0,-1))]
def typedRow812 : LPoly := [(29751,(0,0,0,0,0,0)),(2031,(0,0,0,0,0,1)),(1,(0,0,0,0,1,-1)),(114,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(107,(0,0,0,1,0,0)),(9,(0,0,0,1,0,1)),(6,(0,0,0,1,1,0)),(1,(0,0,1,-1,0,0)),(42,(0,0,1,0,0,-1)),(1426,(0,0,1,0,0,0)),(42,(0,0,1,0,0,1)),(-34,(0,0,1,0,1,0)),(1,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(1,(0,1,-1,0,-1,-1)),(176,(0,1,-1,0,-1,0)),(1,(0,1,-1,0,-1,1)),(7,(0,1,0,-1,-1,0)),(43,(0,1,0,0,-1,-1))]
def typedRow813 : LPoly := [(1247,(0,1,0,0,-1,0)),(43,(0,1,0,0,-1,1)),(29,(0,1,0,0,0,-1)),(963,(0,1,0,0,0,0)),(29,(0,1,0,0,0,1)),(-22,(0,1,0,1,0,0)),(-1,(0,1,0,1,0,1)),(1,(0,1,1,0,0,-1)),(143,(0,1,1,0,0,0)),(1,(0,1,1,0,0,1)),(-1,(0,1,1,1,0,0)),(6,(1,-1,-1,-1,0,0)),(7,(1,-1,0,-1,0,-1)),(68,(1,-1,0,-1,0,0)),(36,(1,-1,0,0,1,0)),(1,(1,-1,1,0,1,0)),(6,(1,0,-1,-1,-1,0)),(1,(1,0,-1,-1,0,-1)),(23,(1,0,-1,-1,0,0)),(33,(1,0,-1,0,0,0))]
def typedRow814 : LPoly := [(-1,(1,0,0,-1,-1,-1)),(-17,(1,0,0,-1,-1,0)),(142,(1,0,0,-1,0,-1)),(663,(1,0,0,-1,0,0)),(50,(1,0,0,0,0,-1)),(1504,(1,0,0,0,0,0)),(50,(1,0,0,0,0,1)),(8,(1,0,0,0,1,0)),(1,(1,0,1,-1,0,-1)),(23,(1,0,1,-1,0,0)),(33,(1,0,1,0,0,0)),(-1,(1,0,1,0,1,0)),(7,(1,1,-1,-1,-1,0)),(1,(1,1,-1,0,-1,0)),(8,(1,1,0,-1,-1,-1)),(91,(1,1,0,-1,-1,0)),(36,(1,1,0,0,-1,0)),(1,(1,1,0,0,0,-1)),(149,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1))]
def typedRow815 : LPoly := [(9,(1,1,1,0,0,0))]
def typedRow816 : LPoly := ((typedRow809++(typedRow810++typedRow811))++((typedRow812++typedRow813)++(typedRow814++typedRow815)))
def typedRow817 : LPoly := [(26,(-1,-1,-1,0,0,0)),(6,(-1,-1,0,0,0,-1)),(166,(-1,-1,0,0,0,0)),(6,(-1,-1,0,0,0,1)),(1,(-1,-1,0,0,1,-1)),(56,(-1,-1,0,0,1,0)),(1,(-1,-1,0,0,1,1)),(86,(-1,-1,0,1,1,0)),(21,(-1,-1,0,1,1,1)),(6,(-1,-1,1,0,1,0)),(16,(-1,-1,1,1,1,0)),(1,(-1,-1,1,1,1,1)),(-6,(-1,0,-1,0,-1,0)),(1,(-1,0,-1,0,0,-1)),(42,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,0,1)),(29,(-1,0,-1,1,0,0)),(5,(-1,0,-1,1,0,1)),(21,(-1,0,0,0,-1,0)),(87,(-1,0,0,0,0,-1))]
def typedRow818 : LPoly := [(931,(-1,0,0,0,0,0)),(87,(-1,0,0,0,0,1)),(364,(-1,0,0,1,0,0)),(151,(-1,0,0,1,0,1)),(-16,(-1,0,0,1,1,0)),(-4,(-1,0,0,1,1,1)),(1,(-1,0,1,0,0,-1)),(42,(-1,0,1,0,0,0)),(1,(-1,0,1,0,0,1)),(29,(-1,0,1,1,0,0)),(5,(-1,0,1,1,0,1)),(12,(-1,0,1,1,1,0)),(1,(-1,0,1,1,1,1)),(6,(-1,1,-1,0,-1,0)),(1,(-1,1,0,0,-1,-1)),(56,(-1,1,0,0,-1,0)),(1,(-1,1,0,0,-1,1)),(57,(-1,1,0,1,0,0)),(16,(-1,1,0,1,0,1)),(12,(-1,1,1,1,0,0))]
def typedRow819 : LPoly := [(1,(-1,1,1,1,0,1)),(-4,(0,-1,-1,-1,0,0)),(5,(0,-1,-1,0,0,-1)),(154,(0,-1,-1,0,0,0)),(5,(0,-1,-1,0,0,1)),(-5,(0,-1,0,-1,0,-1)),(-24,(0,-1,0,-1,0,0)),(40,(0,-1,0,0,0,-1)),(572,(0,-1,0,0,0,0)),(40,(0,-1,0,0,0,1)),(72,(0,-1,0,0,1,-1)),(767,(0,-1,0,0,1,0)),(72,(0,-1,0,0,1,1)),(16,(0,-1,0,1,1,0)),(1,(0,-1,0,1,1,1)),(7,(0,-1,1,0,1,-1)),(196,(0,-1,1,0,1,0)),(7,(0,-1,1,0,1,1)),(1,(0,-1,1,1,1,0)),(-5,(0,0,-1,-1,-1,0))]
def typedRow820 : LPoly := [(4,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,-1,-1)),(-46,(0,0,-1,0,-1,0)),(-1,(0,0,-1,0,-1,1)),(67,(0,0,-1,0,0,-1)),(872,(0,0,-1,0,0,0)),(67,(0,0,-1,0,0,1)),(4,(0,0,-1,1,0,0)),(1,(0,0,0,-1,-1,-1)),(12,(0,0,0,-1,-1,0)),(25,(0,0,0,-1,0,-1)),(99,(0,0,0,-1,0,0)),(5,(0,0,0,0,-1,-1)),(113,(0,0,0,0,-1,0)),(5,(0,0,0,0,-1,1)),(1363,(0,0,0,0,0,-1)),(10662,(0,0,0,0,0,0)),(1363,(0,0,0,0,0,1)),(5,(0,0,0,0,1,-1)),(113,(0,0,0,0,1,0))]
def typedRow821 : LPoly := [(5,(0,0,0,0,1,1)),(99,(0,0,0,1,0,0)),(25,(0,0,0,1,0,1)),(12,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(4,(0,0,1,-1,0,0)),(67,(0,0,1,0,0,-1)),(872,(0,0,1,0,0,0)),(67,(0,0,1,0,0,1)),(-1,(0,0,1,0,1,-1)),(-46,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(4,(0,0,1,1,0,0)),(-5,(0,0,1,1,1,0)),(1,(0,1,-1,-1,-1,0)),(7,(0,1,-1,0,-1,-1)),(196,(0,1,-1,0,-1,0)),(7,(0,1,-1,0,-1,1)),(1,(0,1,0,-1,-1,-1)),(16,(0,1,0,-1,-1,0))]
def typedRow822 : LPoly := [(72,(0,1,0,0,-1,-1)),(767,(0,1,0,0,-1,0)),(72,(0,1,0,0,-1,1)),(40,(0,1,0,0,0,-1)),(572,(0,1,0,0,0,0)),(40,(0,1,0,0,0,1)),(-24,(0,1,0,1,0,0)),(-5,(0,1,0,1,0,1)),(5,(0,1,1,0,0,-1)),(154,(0,1,1,0,0,0)),(5,(0,1,1,0,0,1)),(-4,(0,1,1,1,0,0)),(1,(1,-1,-1,-1,0,-1)),(12,(1,-1,-1,-1,0,0)),(16,(1,-1,0,-1,0,-1)),(57,(1,-1,0,-1,0,0)),(1,(1,-1,0,0,1,-1)),(56,(1,-1,0,0,1,0)),(1,(1,-1,0,0,1,1)),(6,(1,-1,1,0,1,0))]
def typedRow823 : LPoly := [(1,(1,0,-1,-1,-1,-1)),(12,(1,0,-1,-1,-1,0)),(5,(1,0,-1,-1,0,-1)),(29,(1,0,-1,-1,0,0)),(1,(1,0,-1,0,0,-1)),(42,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(-4,(1,0,0,-1,-1,-1)),(-16,(1,0,0,-1,-1,0)),(151,(1,0,0,-1,0,-1)),(364,(1,0,0,-1,0,0)),(87,(1,0,0,0,0,-1)),(931,(1,0,0,0,0,0)),(87,(1,0,0,0,0,1)),(21,(1,0,0,0,1,0)),(5,(1,0,1,-1,0,-1)),(29,(1,0,1,-1,0,0)),(1,(1,0,1,0,0,-1)),(42,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1))]
def typedRow824 : LPoly := [(-6,(1,0,1,0,1,0)),(1,(1,1,-1,-1,-1,-1)),(16,(1,1,-1,-1,-1,0)),(6,(1,1,-1,0,-1,0)),(21,(1,1,0,-1,-1,-1)),(86,(1,1,0,-1,-1,0)),(1,(1,1,0,0,-1,-1)),(56,(1,1,0,0,-1,0)),(1,(1,1,0,0,-1,1)),(6,(1,1,0,0,0,-1)),(166,(1,1,0,0,0,0)),(6,(1,1,0,0,0,1)),(26,(1,1,1,0,0,0))]
def typedRow825 : LPoly := (((typedRow817++typedRow818)++(typedRow819++typedRow820))++((typedRow821++typedRow822)++(typedRow823++typedRow824)))
def typedRow826 : LPoly := [(1,(-1,-1,-1,0,0,-1)),(27,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,0,0,1)),(10,(-1,-1,0,0,0,-1)),(78,(-1,-1,0,0,0,0)),(10,(-1,-1,0,0,0,1)),(4,(-1,-1,0,0,1,-1)),(35,(-1,-1,0,0,1,0)),(4,(-1,-1,0,0,1,1)),(35,(-1,-1,0,1,1,0)),(20,(-1,-1,0,1,1,1)),(9,(-1,-1,1,0,1,0)),(13,(-1,-1,1,1,1,0)),(4,(-1,-1,1,1,1,1)),(-9,(-1,0,-1,0,-1,0)),(3,(-1,0,-1,0,0,-1)),(18,(-1,0,-1,0,0,0)),(3,(-1,0,-1,0,0,1)),(16,(-1,0,-1,1,0,0)),(7,(-1,0,-1,1,0,1))]
def typedRow827 : LPoly := [(1,(-1,0,0,0,-1,-1)),(20,(-1,0,0,0,-1,0)),(1,(-1,0,0,0,-1,1)),(58,(-1,0,0,0,0,-1)),(255,(-1,0,0,0,0,0)),(58,(-1,0,0,0,0,1)),(95,(-1,0,0,1,0,0)),(68,(-1,0,0,1,0,1)),(-4,(-1,0,0,1,1,0)),(-4,(-1,0,0,1,1,1)),(3,(-1,0,1,0,0,-1)),(18,(-1,0,1,0,0,0)),(3,(-1,0,1,0,0,1)),(16,(-1,0,1,1,0,0)),(7,(-1,0,1,1,0,1)),(9,(-1,0,1,1,1,0)),(3,(-1,0,1,1,1,1)),(9,(-1,1,-1,0,-1,0)),(4,(-1,1,0,0,-1,-1)),(35,(-1,1,0,0,-1,0))]
def typedRow828 : LPoly := [(4,(-1,1,0,0,-1,1)),(19,(-1,1,0,1,0,0)),(13,(-1,1,0,1,0,1)),(9,(-1,1,1,1,0,0)),(3,(-1,1,1,1,0,1)),(-1,(0,-1,-1,-1,0,-1)),(-4,(0,-1,-1,-1,0,0)),(7,(0,-1,-1,0,0,-1)),(69,(0,-1,-1,0,0,0)),(7,(0,-1,-1,0,0,1)),(-6,(0,-1,0,-1,0,-1)),(-9,(0,-1,0,-1,0,0)),(22,(0,-1,0,0,0,-1)),(154,(0,-1,0,0,0,0)),(22,(0,-1,0,0,0,1)),(48,(0,-1,0,0,1,-1)),(210,(0,-1,0,0,1,0)),(48,(0,-1,0,0,1,1)),(13,(0,-1,0,1,1,0)),(4,(0,-1,0,1,1,1))]
def typedRow829 : LPoly := [(13,(0,-1,1,0,1,-1)),(86,(0,-1,1,0,1,0)),(13,(0,-1,1,0,1,1)),(3,(0,-1,1,1,1,0)),(-1,(0,0,-1,-1,-1,-1)),(-7,(0,0,-1,-1,-1,0)),(1,(0,0,-1,-1,0,-1)),(4,(0,0,-1,-1,0,0)),(-3,(0,0,-1,0,-1,-1)),(-21,(0,0,-1,0,-1,0)),(-3,(0,0,-1,0,-1,1)),(41,(0,0,-1,0,0,-1)),(239,(0,0,-1,0,0,0)),(41,(0,0,-1,0,0,1)),(4,(0,0,-1,1,0,0)),(1,(0,0,-1,1,0,1)),(3,(0,0,0,-1,-1,-1)),(9,(0,0,0,-1,-1,0)),(23,(0,0,0,-1,0,-1)),(38,(0,0,0,-1,0,0))]
def typedRow830 : LPoly := [(7,(0,0,0,0,-1,-1)),(44,(0,0,0,0,-1,0)),(7,(0,0,0,0,-1,1)),(404,(0,0,0,0,0,-1)),(1784,(0,0,0,0,0,0)),(404,(0,0,0,0,0,1)),(7,(0,0,0,0,1,-1)),(44,(0,0,0,0,1,0)),(7,(0,0,0,0,1,1)),(38,(0,0,0,1,0,0)),(23,(0,0,0,1,0,1)),(9,(0,0,0,1,1,0)),(3,(0,0,0,1,1,1)),(1,(0,0,1,-1,0,-1)),(4,(0,0,1,-1,0,0)),(41,(0,0,1,0,0,-1)),(239,(0,0,1,0,0,0)),(41,(0,0,1,0,0,1)),(-3,(0,0,1,0,1,-1)),(-21,(0,0,1,0,1,0))]
def typedRow831 : LPoly := [(-3,(0,0,1,0,1,1)),(4,(0,0,1,1,0,0)),(1,(0,0,1,1,0,1)),(-7,(0,0,1,1,1,0)),(-1,(0,0,1,1,1,1)),(3,(0,1,-1,-1,-1,0)),(13,(0,1,-1,0,-1,-1)),(86,(0,1,-1,0,-1,0)),(13,(0,1,-1,0,-1,1)),(4,(0,1,0,-1,-1,-1)),(13,(0,1,0,-1,-1,0)),(48,(0,1,0,0,-1,-1)),(210,(0,1,0,0,-1,0)),(48,(0,1,0,0,-1,1)),(22,(0,1,0,0,0,-1)),(154,(0,1,0,0,0,0)),(22,(0,1,0,0,0,1)),(-9,(0,1,0,1,0,0)),(-6,(0,1,0,1,0,1)),(7,(0,1,1,0,0,-1))]
def typedRow832 : LPoly := [(69,(0,1,1,0,0,0)),(7,(0,1,1,0,0,1)),(-4,(0,1,1,1,0,0)),(-1,(0,1,1,1,0,1)),(3,(1,-1,-1,-1,0,-1)),(9,(1,-1,-1,-1,0,0)),(13,(1,-1,0,-1,0,-1)),(19,(1,-1,0,-1,0,0)),(4,(1,-1,0,0,1,-1)),(35,(1,-1,0,0,1,0)),(4,(1,-1,0,0,1,1)),(9,(1,-1,1,0,1,0)),(3,(1,0,-1,-1,-1,-1)),(9,(1,0,-1,-1,-1,0)),(7,(1,0,-1,-1,0,-1)),(16,(1,0,-1,-1,0,0)),(3,(1,0,-1,0,0,-1)),(18,(1,0,-1,0,0,0)),(3,(1,0,-1,0,0,1)),(-4,(1,0,0,-1,-1,-1))]
def typedRow833 : LPoly := [(-4,(1,0,0,-1,-1,0)),(68,(1,0,0,-1,0,-1)),(95,(1,0,0,-1,0,0)),(58,(1,0,0,0,0,-1)),(255,(1,0,0,0,0,0)),(58,(1,0,0,0,0,1)),(1,(1,0,0,0,1,-1)),(20,(1,0,0,0,1,0)),(1,(1,0,0,0,1,1)),(7,(1,0,1,-1,0,-1)),(16,(1,0,1,-1,0,0)),(3,(1,0,1,0,0,-1)),(18,(1,0,1,0,0,0)),(3,(1,0,1,0,0,1)),(-9,(1,0,1,0,1,0)),(4,(1,1,-1,-1,-1,-1)),(13,(1,1,-1,-1,-1,0)),(9,(1,1,-1,0,-1,0)),(20,(1,1,0,-1,-1,-1)),(35,(1,1,0,-1,-1,0))]
def typedRow834 : LPoly := [(4,(1,1,0,0,-1,-1)),(35,(1,1,0,0,-1,0)),(4,(1,1,0,0,-1,1)),(10,(1,1,0,0,0,-1)),(78,(1,1,0,0,0,0)),(10,(1,1,0,0,0,1)),(1,(1,1,1,0,0,-1)),(27,(1,1,1,0,0,0)),(1,(1,1,1,0,0,1))]
def typedRow835 : LPoly := (((typedRow826++typedRow827)++(typedRow828++typedRow829))++((typedRow830++typedRow831)++(typedRow832++(typedRow833++typedRow834))))
def typedRow836 : LPoly := [(2,(-1,-1,-1,0,0,-1)),(7,(-1,-1,-1,0,0,0)),(2,(-1,-1,-1,0,0,1)),(4,(-1,-1,0,0,0,-1)),(11,(-1,-1,0,0,0,0)),(4,(-1,-1,0,0,0,1)),(3,(-1,-1,0,0,1,-1)),(6,(-1,-1,0,0,1,0)),(3,(-1,-1,0,0,1,1)),(5,(-1,-1,0,1,1,0)),(5,(-1,-1,0,1,1,1)),(1,(-1,-1,1,0,1,-1)),(2,(-1,-1,1,0,1,0)),(1,(-1,-1,1,0,1,1)),(3,(-1,-1,1,1,1,0)),(3,(-1,-1,1,1,1,1)),(-1,(-1,0,-1,0,-1,-1)),(-2,(-1,0,-1,0,-1,0)),(-1,(-1,0,-1,0,-1,1)),(1,(-1,0,-1,0,0,-1))]
def typedRow837 : LPoly := [(2,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,0,1)),(3,(-1,0,-1,1,0,0)),(3,(-1,0,-1,1,0,1)),(2,(-1,0,0,0,-1,-1)),(4,(-1,0,0,0,-1,0)),(2,(-1,0,0,0,-1,1)),(10,(-1,0,0,0,0,-1)),(23,(-1,0,0,0,0,0)),(10,(-1,0,0,0,0,1)),(9,(-1,0,0,1,0,0)),(9,(-1,0,0,1,0,1)),(1,(-1,0,1,0,0,-1)),(2,(-1,0,1,0,0,0)),(1,(-1,0,1,0,0,1)),(3,(-1,0,1,1,0,0)),(3,(-1,0,1,1,0,1)),(2,(-1,0,1,1,1,0)),(2,(-1,0,1,1,1,1)),(1,(-1,1,-1,0,-1,-1))]
def typedRow838 : LPoly := [(2,(-1,1,-1,0,-1,0)),(1,(-1,1,-1,0,-1,1)),(3,(-1,1,0,0,-1,-1)),(6,(-1,1,0,0,-1,0)),(3,(-1,1,0,0,-1,1)),(2,(-1,1,0,1,0,0)),(2,(-1,1,0,1,0,1)),(2,(-1,1,1,1,0,0)),(2,(-1,1,1,1,0,1)),(-1,(0,-1,-1,-1,0,-1)),(-1,(0,-1,-1,-1,0,0)),(2,(0,-1,-1,0,0,-1)),(9,(0,-1,-1,0,0,0)),(2,(0,-1,-1,0,0,1)),(-1,(0,-1,0,-1,0,-1)),(-1,(0,-1,0,-1,0,0)),(4,(0,-1,0,0,0,-1)),(13,(0,-1,0,0,0,0)),(4,(0,-1,0,0,0,1)),(9,(0,-1,0,0,1,-1))]
def typedRow839 : LPoly := [(18,(0,-1,0,0,1,0)),(9,(0,-1,0,0,1,1)),(3,(0,-1,0,1,1,0)),(3,(0,-1,0,1,1,1)),(5,(0,-1,1,0,1,-1)),(10,(0,-1,1,0,1,0)),(5,(0,-1,1,0,1,1)),(1,(0,-1,1,1,1,0)),(1,(0,-1,1,1,1,1)),(-2,(0,0,-1,-1,-1,-1)),(-2,(0,0,-1,-1,-1,0)),(1,(0,0,-1,-1,0,-1)),(1,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,-1,-1)),(-2,(0,0,-1,0,-1,0)),(-1,(0,0,-1,0,-1,1)),(7,(0,0,-1,0,0,-1)),(20,(0,0,-1,0,0,0)),(7,(0,0,-1,0,0,1)),(1,(0,0,-1,1,0,0))]
def typedRow840 : LPoly := [(1,(0,0,-1,1,0,1)),(2,(0,0,0,-1,-1,-1)),(2,(0,0,0,-1,-1,0)),(5,(0,0,0,-1,0,-1)),(5,(0,0,0,-1,0,0)),(2,(0,0,0,0,-1,-1)),(4,(0,0,0,0,-1,0)),(2,(0,0,0,0,-1,1)),(36,(0,0,0,0,0,-1)),(96,(0,0,0,0,0,0)),(36,(0,0,0,0,0,1)),(2,(0,0,0,0,1,-1)),(4,(0,0,0,0,1,0)),(2,(0,0,0,0,1,1)),(5,(0,0,0,1,0,0)),(5,(0,0,0,1,0,1)),(2,(0,0,0,1,1,0)),(2,(0,0,0,1,1,1)),(1,(0,0,1,-1,0,-1)),(1,(0,0,1,-1,0,0))]
def typedRow841 : LPoly := [(7,(0,0,1,0,0,-1)),(20,(0,0,1,0,0,0)),(7,(0,0,1,0,0,1)),(-1,(0,0,1,0,1,-1)),(-2,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(1,(0,0,1,1,0,0)),(1,(0,0,1,1,0,1)),(-2,(0,0,1,1,1,0)),(-2,(0,0,1,1,1,1)),(1,(0,1,-1,-1,-1,-1)),(1,(0,1,-1,-1,-1,0)),(5,(0,1,-1,0,-1,-1)),(10,(0,1,-1,0,-1,0)),(5,(0,1,-1,0,-1,1)),(3,(0,1,0,-1,-1,-1)),(3,(0,1,0,-1,-1,0)),(9,(0,1,0,0,-1,-1)),(18,(0,1,0,0,-1,0)),(9,(0,1,0,0,-1,1))]
def typedRow842 : LPoly := [(4,(0,1,0,0,0,-1)),(13,(0,1,0,0,0,0)),(4,(0,1,0,0,0,1)),(-1,(0,1,0,1,0,0)),(-1,(0,1,0,1,0,1)),(2,(0,1,1,0,0,-1)),(9,(0,1,1,0,0,0)),(2,(0,1,1,0,0,1)),(-1,(0,1,1,1,0,0)),(-1,(0,1,1,1,0,1)),(2,(1,-1,-1,-1,0,-1)),(2,(1,-1,-1,-1,0,0)),(2,(1,-1,0,-1,0,-1)),(2,(1,-1,0,-1,0,0)),(3,(1,-1,0,0,1,-1)),(6,(1,-1,0,0,1,0)),(3,(1,-1,0,0,1,1)),(1,(1,-1,1,0,1,-1)),(2,(1,-1,1,0,1,0)),(1,(1,-1,1,0,1,1))]
def typedRow843 : LPoly := [(2,(1,0,-1,-1,-1,-1)),(2,(1,0,-1,-1,-1,0)),(3,(1,0,-1,-1,0,-1)),(3,(1,0,-1,-1,0,0)),(1,(1,0,-1,0,0,-1)),(2,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(9,(1,0,0,-1,0,-1)),(9,(1,0,0,-1,0,0)),(10,(1,0,0,0,0,-1)),(23,(1,0,0,0,0,0)),(10,(1,0,0,0,0,1)),(2,(1,0,0,0,1,-1)),(4,(1,0,0,0,1,0)),(2,(1,0,0,0,1,1)),(3,(1,0,1,-1,0,-1)),(3,(1,0,1,-1,0,0)),(1,(1,0,1,0,0,-1)),(2,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1))]
def typedRow844 : LPoly := [(-1,(1,0,1,0,1,-1)),(-2,(1,0,1,0,1,0)),(-1,(1,0,1,0,1,1)),(3,(1,1,-1,-1,-1,-1)),(3,(1,1,-1,-1,-1,0)),(1,(1,1,-1,0,-1,-1)),(2,(1,1,-1,0,-1,0)),(1,(1,1,-1,0,-1,1)),(5,(1,1,0,-1,-1,-1)),(5,(1,1,0,-1,-1,0)),(3,(1,1,0,0,-1,-1)),(6,(1,1,0,0,-1,0)),(3,(1,1,0,0,-1,1)),(4,(1,1,0,0,0,-1)),(11,(1,1,0,0,0,0)),(4,(1,1,0,0,0,1)),(2,(1,1,1,0,0,-1)),(7,(1,1,1,0,0,0)),(2,(1,1,1,0,0,1))]
def typedRow845 : LPoly := (((typedRow836++typedRow837)++(typedRow838++typedRow839))++((typedRow840++typedRow841)++(typedRow842++(typedRow843++typedRow844))))
def SixDet22RootSum0Val : UPoly := [(0,typedRow790),(1,typedRow791),(2,typedRow792),(3,typedRow793),(4,typedRow794),(5,typedRow797),(6,typedRow802),(7,typedRow808),(8,typedRow816),(9,typedRow825),(10,typedRow835),(11,typedRow845)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22RootSum0Eq : addUP SixDet22RootTerm0Val SixDet22RootSum1Val = SixDet22RootSum0Val := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet22S0_0_1_2_3_4_5_6_7_8_9_10 : detFuel 11 SixDet22M [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] 0 = SixDet22UP := by
  change addUP (mulEntry (Entry.diag 2) (detFuel 10 SixDet22M [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] 1)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 10 SixDet22M [0, 2, 3, 4, 5, 6, 7, 8, 9, 10] 1))) (addUP (mulEntry (Entry.off (0, 0, 1, 0, 0, 0)) (detFuel 10 SixDet22M [0, 1, 3, 4, 5, 6, 7, 8, 9, 10] 1)) ([]))) = SixDet22UP
  rw [SixDet22S1_1_2_3_4_5_6_7_8_9_10, SixDet22S1_0_2_3_4_5_6_7_8_9_10, SixDet22S1_0_1_3_4_5_6_7_8_9_10]
  rw [SixDet22RootTerm0Eq, SixDet22RootTerm1Eq, SixDet22RootTerm2Eq]
  rw [SixDet22RootSum2Eq, SixDet22RootSum1Eq, SixDet22RootSum0Eq]
  rfl

lemma SixDet22Eq : detFuel 11 SixDet22M (List.finRange 11) 0 = SixDet22UP :=
  SixDet22S0_0_1_2_3_4_5_6_7_8_9_10
end Astra2.BenzenoidSix
end

section
namespace Astra2.BenzenoidSix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.BenzenoidFive (traceAbs_reindex_eq traceAbs_bipartite_le_of_det_le)
open scoped BigOperators Matrix ComplexConjugate
local instance instDecEdgeSixCase22 (H : Finset (ℤ × ℤ)) (u v : ℤ × ℤ × Bool) : Decidable (IsEdge H u v) := by
  unfold IsEdge; infer_instance

def SixCase22H : Finset (ℤ × ℤ) := {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, -1)}
def SixCase22L : Fin 11 → ℤ × ℤ × Bool
  | ⟨0, _⟩ => (-1, 2, false)
  | ⟨1, _⟩ => (-1, 1, false)
  | ⟨2, _⟩ => (0, 1, false)
  | ⟨3, _⟩ => (1, 0, false)
  | ⟨4, _⟩ => (0, 0, false)
  | ⟨5, _⟩ => (-1, -1, false)
  | ⟨6, _⟩ => (-1, 0, false)
  | ⟨7, _⟩ => (0, -1, false)
  | ⟨8, _⟩ => (1, -2, false)
  | ⟨9, _⟩ => (1, -1, false)
  | ⟨10, _⟩ => (2, -2, false)
def SixCase22R : Fin 12 → ℤ × ℤ × Bool
  | ⟨0, _⟩ => (-1, 0, true)
  | ⟨1, _⟩ => (-1, 1, true)
  | ⟨2, _⟩ => (-1, 2, true)
  | ⟨3, _⟩ => (0, -1, true)
  | ⟨4, _⟩ => (0, 0, true)
  | ⟨5, _⟩ => (0, 1, true)
  | ⟨6, _⟩ => (0, 2, true)
  | ⟨7, _⟩ => (1, -1, true)
  | ⟨8, _⟩ => (1, 0, true)
  | ⟨9, _⟩ => (1, 1, true)
  | ⟨10, _⟩ => (2, -2, true)
  | ⟨11, _⟩ => (2, -1, true)
def SixCase22V : Fin 11 ⊕ Fin 12 → ℤ × ℤ × Bool
  | Sum.inl i => SixCase22L i
  | Sum.inr j => SixCase22R j
def SixCase22Code (v : ℤ × ℤ × Bool) : Fin 11 ⊕ Fin 12 :=
  if v = (-1, 2, false) then Sum.inl 0 else
  if v = (-1, 1, false) then Sum.inl 1 else
  if v = (0, 1, false) then Sum.inl 2 else
  if v = (1, 0, false) then Sum.inl 3 else
  if v = (0, 0, false) then Sum.inl 4 else
  if v = (-1, -1, false) then Sum.inl 5 else
  if v = (-1, 0, false) then Sum.inl 6 else
  if v = (0, -1, false) then Sum.inl 7 else
  if v = (1, -2, false) then Sum.inl 8 else
  if v = (1, -1, false) then Sum.inl 9 else
  if v = (2, -2, false) then Sum.inl 10 else
  if v = (-1, 0, true) then Sum.inr 0 else
  if v = (-1, 1, true) then Sum.inr 1 else
  if v = (-1, 2, true) then Sum.inr 2 else
  if v = (0, -1, true) then Sum.inr 3 else
  if v = (0, 0, true) then Sum.inr 4 else
  if v = (0, 1, true) then Sum.inr 5 else
  if v = (0, 2, true) then Sum.inr 6 else
  if v = (1, -1, true) then Sum.inr 7 else
  if v = (1, 0, true) then Sum.inr 8 else
  if v = (1, 1, true) then Sum.inr 9 else
  if v = (2, -2, true) then Sum.inr 10 else
  if v = (2, -1, true) then Sum.inr 11 else
  Sum.inl 0
def SixCase22Adj (i : Fin 11) (j : Fin 12) : Bool :=
  match i.val, j.val with
  | 0, 2 => true
  | 0, 6 => true
  | 1, 1 => true
  | 1, 2 => true
  | 1, 5 => true
  | 2, 5 => true
  | 2, 6 => true
  | 2, 9 => true
  | 3, 8 => true
  | 3, 9 => true
  | 4, 4 => true
  | 4, 5 => true
  | 4, 8 => true
  | 5, 0 => true
  | 5, 3 => true
  | 6, 0 => true
  | 6, 1 => true
  | 6, 4 => true
  | 7, 3 => true
  | 7, 4 => true
  | 7, 7 => true
  | 8, 7 => true
  | 8, 10 => true
  | 9, 7 => true
  | 9, 8 => true
  | 9, 11 => true
  | 10, 10 => true
  | 10, 11 => true
  | _, _ => false
def SixCase22Vec (i : Fin 11) (j : Fin 12) : Exp6 :=
  match i.val, j.val with
  | 7, 4 => (1, 0, 0, 0, 0, 0)
  | 4, 5 => (0, 1, 0, 0, 0, 0)
  | 2, 6 => (0, 0, 1, 0, 0, 0)
  | 9, 8 => (0, 0, 0, 1, 0, 0)
  | 3, 9 => (0, 0, 0, 0, 1, 0)
  | 10, 11 => (0, 0, 0, 0, 0, 1)
  | _, _ => zeroVec
def SixCase22M (i k : Fin 11) : Entry :=
  match i.val, k.val with
  | 0, 0 => Entry.diag 2
  | 0, 1 => Entry.off (0, 0, 0, 0, 0, 0)
  | 0, 2 => Entry.off (0, 0, -1, 0, 0, 0)
  | 1, 0 => Entry.off (0, 0, 0, 0, 0, 0)
  | 1, 1 => Entry.diag 3
  | 1, 2 => Entry.off (0, 0, 0, 0, 0, 0)
  | 1, 4 => Entry.off (0, -1, 0, 0, 0, 0)
  | 1, 6 => Entry.off (0, 0, 0, 0, 0, 0)
  | 2, 0 => Entry.off (0, 0, 1, 0, 0, 0)
  | 2, 1 => Entry.off (0, 0, 0, 0, 0, 0)
  | 2, 2 => Entry.diag 3
  | 2, 3 => Entry.off (0, 0, 0, 0, -1, 0)
  | 2, 4 => Entry.off (0, -1, 0, 0, 0, 0)
  | 3, 2 => Entry.off (0, 0, 0, 0, 1, 0)
  | 3, 3 => Entry.diag 2
  | 3, 4 => Entry.off (0, 0, 0, 0, 0, 0)
  | 3, 9 => Entry.off (0, 0, 0, -1, 0, 0)
  | 4, 1 => Entry.off (0, 1, 0, 0, 0, 0)
  | 4, 2 => Entry.off (0, 1, 0, 0, 0, 0)
  | 4, 3 => Entry.off (0, 0, 0, 0, 0, 0)
  | 4, 4 => Entry.diag 3
  | 4, 6 => Entry.off (0, 0, 0, 0, 0, 0)
  | 4, 7 => Entry.off (-1, 0, 0, 0, 0, 0)
  | 4, 9 => Entry.off (0, 0, 0, -1, 0, 0)
  | 5, 5 => Entry.diag 2
  | 5, 6 => Entry.off (0, 0, 0, 0, 0, 0)
  | 5, 7 => Entry.off (0, 0, 0, 0, 0, 0)
  | 6, 1 => Entry.off (0, 0, 0, 0, 0, 0)
  | 6, 4 => Entry.off (0, 0, 0, 0, 0, 0)
  | 6, 5 => Entry.off (0, 0, 0, 0, 0, 0)
  | 6, 6 => Entry.diag 3
  | 6, 7 => Entry.off (-1, 0, 0, 0, 0, 0)
  | 7, 4 => Entry.off (1, 0, 0, 0, 0, 0)
  | 7, 5 => Entry.off (0, 0, 0, 0, 0, 0)
  | 7, 6 => Entry.off (1, 0, 0, 0, 0, 0)
  | 7, 7 => Entry.diag 3
  | 7, 8 => Entry.off (0, 0, 0, 0, 0, 0)
  | 7, 9 => Entry.off (0, 0, 0, 0, 0, 0)
  | 8, 7 => Entry.off (0, 0, 0, 0, 0, 0)
  | 8, 8 => Entry.diag 2
  | 8, 9 => Entry.off (0, 0, 0, 0, 0, 0)
  | 8, 10 => Entry.off (0, 0, 0, 0, 0, 0)
  | 9, 3 => Entry.off (0, 0, 0, 1, 0, 0)
  | 9, 4 => Entry.off (0, 0, 0, 1, 0, 0)
  | 9, 7 => Entry.off (0, 0, 0, 0, 0, 0)
  | 9, 8 => Entry.off (0, 0, 0, 0, 0, 0)
  | 9, 9 => Entry.diag 3
  | 9, 10 => Entry.off (0, 0, 0, 0, 0, -1)
  | 10, 8 => Entry.off (0, 0, 0, 0, 0, 0)
  | 10, 9 => Entry.off (0, 0, 0, 0, 0, 1)
  | 10, 10 => Entry.diag 2
  | _, _ => Entry.zero
def SixCase22Gauge (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) : ℤ × ℤ × Bool → ℝ := fun v =>
  if v = (-1, 2, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (-1, 2, true) + (-θ (-1, 2, false) (-1, 2, true)) else
  if v = (-1, 1, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) else
  if v = (0, 1, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (0, 1, true) + (-θ (0, 1, false) (0, 1, true)) else
  if v = (1, 0, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) + (-θ (0, 0, false) (0, 0, true)) + θ (0, 0, false) (1, 0, true) + (-θ (1, 0, false) (1, 0, true)) else
  if v = (0, 0, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) + (-θ (0, 0, false) (0, 0, true)) else
  if v = (-1, -1, false) then 0 else
  if v = (-1, 0, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) else
  if v = (0, -1, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) else
  if v = (1, -2, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) + θ (0, -1, false) (1, -1, true) + (-θ (1, -2, false) (1, -1, true)) else
  if v = (1, -1, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) + θ (0, -1, false) (1, -1, true) + (-θ (1, -1, false) (1, -1, true)) else
  if v = (2, -2, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) + θ (0, -1, false) (1, -1, true) + (-θ (1, -2, false) (1, -1, true)) + θ (1, -2, false) (2, -2, true) + (-θ (2, -2, false) (2, -2, true)) else
  if v = (-1, 0, true) then θ (-1, -1, false) (-1, 0, true) else
  if v = (-1, 1, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) else
  if v = (-1, 2, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (-1, 2, true) else
  if v = (0, -1, true) then θ (-1, -1, false) (0, -1, true) else
  if v = (0, 0, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) else
  if v = (0, 1, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (0, 1, true) else
  if v = (0, 2, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (-1, 2, true) + (-θ (-1, 2, false) (-1, 2, true)) + θ (-1, 2, false) (0, 2, true) else
  if v = (1, -1, true) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) + θ (0, -1, false) (1, -1, true) else
  if v = (1, 0, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) + (-θ (0, 0, false) (0, 0, true)) + θ (0, 0, false) (1, 0, true) else
  if v = (1, 1, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (0, 1, true) + (-θ (0, 1, false) (0, 1, true)) + θ (0, 1, false) (1, 1, true) else
  if v = (2, -2, true) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) + θ (0, -1, false) (1, -1, true) + (-θ (1, -2, false) (1, -1, true)) + θ (1, -2, false) (2, -2, true) else
  if v = (2, -1, true) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) + θ (0, -1, false) (1, -1, true) + (-θ (1, -1, false) (1, -1, true)) + θ (1, -1, false) (2, -1, true) else
  0
def SixCase22Flux (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) : Fin 6 → ℝ
  | ⟨0, _⟩ => θ (0, -1, false) (0, 0, true) + SixCase22Gauge θ (0, -1, false) - SixCase22Gauge θ (0, 0, true)
  | ⟨1, _⟩ => θ (0, 0, false) (0, 1, true) + SixCase22Gauge θ (0, 0, false) - SixCase22Gauge θ (0, 1, true)
  | ⟨2, _⟩ => θ (0, 1, false) (0, 2, true) + SixCase22Gauge θ (0, 1, false) - SixCase22Gauge θ (0, 2, true)
  | ⟨3, _⟩ => θ (1, -1, false) (1, 0, true) + SixCase22Gauge θ (1, -1, false) - SixCase22Gauge θ (1, 0, true)
  | ⟨4, _⟩ => θ (1, 0, false) (1, 1, true) + SixCase22Gauge θ (1, 0, false) - SixCase22Gauge θ (1, 1, true)
  | ⟨5, _⟩ => θ (2, -2, false) (2, -1, true) + SixCase22Gauge θ (2, -2, false) - SixCase22Gauge θ (2, -1, true)
lemma SixCase22Code_left : Function.LeftInverse SixCase22Code SixCase22V := by
  have h : ∀ x : Fin 11 ⊕ Fin 12, SixCase22Code (SixCase22V x) = x := by decide
  exact h

lemma SixCase22V_mem (x : Fin 11 ⊕ Fin 12) : SixCase22V x ∈ verts SixCase22H := by
  have h : ∀ x : Fin 11 ⊕ Fin 12, SixCase22V x ∈ verts SixCase22H := by decide
  exact h x

lemma SixCase22V_card : Fintype.card (Fin 11 ⊕ Fin 12) = (verts SixCase22H).card := by decide

noncomputable def SixCase22Equiv : Fin 11 ⊕ Fin 12 ≃ verts SixCase22H :=
  Equiv.ofBijective (fun x => ⟨SixCase22V x, SixCase22V_mem x⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ h => SixCase22Code_left.injective (congrArg Subtype.val h), by rw [Fintype.card_coe]; exact SixCase22V_card⟩)

lemma SixCase22Edge_LL (i j : Fin 11) : ¬ IsEdge SixCase22H (SixCase22L i) (SixCase22L j) := by
  have h : ∀ i j : Fin 11, ¬ IsEdge SixCase22H (SixCase22L i) (SixCase22L j) := by decide
  exact h i j
lemma SixCase22Edge_RR (i j : Fin 12) : ¬ IsEdge SixCase22H (SixCase22R i) (SixCase22R j) := by
  have h : ∀ i j : Fin 12, ¬ IsEdge SixCase22H (SixCase22R i) (SixCase22R j) := by decide
  exact h i j
lemma SixCase22Edge_LR (i : Fin 11) (j : Fin 12) : IsEdge SixCase22H (SixCase22L i) (SixCase22R j) ↔ SixCase22Adj i j=true := by
  have h : ∀ (i : Fin 11) (j : Fin 12), IsEdge SixCase22H (SixCase22L i) (SixCase22R j) ↔ SixCase22Adj i j=true := by decide
  exact h i j
lemma SixCase22Edge_RL (j : Fin 12) (i : Fin 11) : IsEdge SixCase22H (SixCase22R j) (SixCase22L i) ↔ SixCase22Adj i j=true := by
  have h : ∀ (i : Fin 11) (j : Fin 12), IsEdge SixCase22H (SixCase22R j) (SixCase22L i) ↔ SixCase22Adj i j=true := by decide
  exact h i j

lemma SixCase22EdgePhaseRow0 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase22Adj 0 k=true) :
    θ (SixCase22L 0) (SixCase22R k) + SixCase22Gauge θ (SixCase22L 0) - SixCase22Gauge θ (SixCase22R k) =
      dotVec (SixCase22Vec 0 k) (SixCase22Flux θ) := by
  fin_cases k <;> simp [SixCase22Adj] at h <;>
    simp [SixCase22L,SixCase22R,SixCase22Gauge,SixCase22Vec,SixCase22Flux,dotVec,zeroVec] <;> try ring

lemma SixCase22EdgePhaseRow1 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase22Adj 1 k=true) :
    θ (SixCase22L 1) (SixCase22R k) + SixCase22Gauge θ (SixCase22L 1) - SixCase22Gauge θ (SixCase22R k) =
      dotVec (SixCase22Vec 1 k) (SixCase22Flux θ) := by
  fin_cases k <;> simp [SixCase22Adj] at h <;>
    simp [SixCase22L,SixCase22R,SixCase22Gauge,SixCase22Vec,SixCase22Flux,dotVec,zeroVec] <;> try ring

lemma SixCase22EdgePhaseRow2 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase22Adj 2 k=true) :
    θ (SixCase22L 2) (SixCase22R k) + SixCase22Gauge θ (SixCase22L 2) - SixCase22Gauge θ (SixCase22R k) =
      dotVec (SixCase22Vec 2 k) (SixCase22Flux θ) := by
  fin_cases k <;> simp [SixCase22Adj] at h <;>
    simp [SixCase22L,SixCase22R,SixCase22Gauge,SixCase22Vec,SixCase22Flux,dotVec,zeroVec] <;> try ring

lemma SixCase22EdgePhaseRow3 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase22Adj 3 k=true) :
    θ (SixCase22L 3) (SixCase22R k) + SixCase22Gauge θ (SixCase22L 3) - SixCase22Gauge θ (SixCase22R k) =
      dotVec (SixCase22Vec 3 k) (SixCase22Flux θ) := by
  fin_cases k <;> simp [SixCase22Adj] at h <;>
    simp [SixCase22L,SixCase22R,SixCase22Gauge,SixCase22Vec,SixCase22Flux,dotVec,zeroVec] <;> try ring

lemma SixCase22EdgePhaseRow4 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase22Adj 4 k=true) :
    θ (SixCase22L 4) (SixCase22R k) + SixCase22Gauge θ (SixCase22L 4) - SixCase22Gauge θ (SixCase22R k) =
      dotVec (SixCase22Vec 4 k) (SixCase22Flux θ) := by
  fin_cases k <;> simp [SixCase22Adj] at h <;>
    simp [SixCase22L,SixCase22R,SixCase22Gauge,SixCase22Vec,SixCase22Flux,dotVec,zeroVec] <;> try ring

lemma SixCase22EdgePhaseRow5 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase22Adj 5 k=true) :
    θ (SixCase22L 5) (SixCase22R k) + SixCase22Gauge θ (SixCase22L 5) - SixCase22Gauge θ (SixCase22R k) =
      dotVec (SixCase22Vec 5 k) (SixCase22Flux θ) := by
  fin_cases k <;> simp [SixCase22Adj] at h <;>
    simp [SixCase22L,SixCase22R,SixCase22Gauge,SixCase22Vec,SixCase22Flux,dotVec,zeroVec] <;> try ring

lemma SixCase22EdgePhaseRow6 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase22Adj 6 k=true) :
    θ (SixCase22L 6) (SixCase22R k) + SixCase22Gauge θ (SixCase22L 6) - SixCase22Gauge θ (SixCase22R k) =
      dotVec (SixCase22Vec 6 k) (SixCase22Flux θ) := by
  fin_cases k <;> simp [SixCase22Adj] at h <;>
    simp [SixCase22L,SixCase22R,SixCase22Gauge,SixCase22Vec,SixCase22Flux,dotVec,zeroVec] <;> try ring

lemma SixCase22EdgePhaseRow7 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase22Adj 7 k=true) :
    θ (SixCase22L 7) (SixCase22R k) + SixCase22Gauge θ (SixCase22L 7) - SixCase22Gauge θ (SixCase22R k) =
      dotVec (SixCase22Vec 7 k) (SixCase22Flux θ) := by
  fin_cases k <;> simp [SixCase22Adj] at h <;>
    simp [SixCase22L,SixCase22R,SixCase22Gauge,SixCase22Vec,SixCase22Flux,dotVec,zeroVec] <;> try ring

lemma SixCase22EdgePhaseRow8 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase22Adj 8 k=true) :
    θ (SixCase22L 8) (SixCase22R k) + SixCase22Gauge θ (SixCase22L 8) - SixCase22Gauge θ (SixCase22R k) =
      dotVec (SixCase22Vec 8 k) (SixCase22Flux θ) := by
  fin_cases k <;> simp [SixCase22Adj] at h <;>
    simp [SixCase22L,SixCase22R,SixCase22Gauge,SixCase22Vec,SixCase22Flux,dotVec,zeroVec] <;> try ring

lemma SixCase22EdgePhaseRow9 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase22Adj 9 k=true) :
    θ (SixCase22L 9) (SixCase22R k) + SixCase22Gauge θ (SixCase22L 9) - SixCase22Gauge θ (SixCase22R k) =
      dotVec (SixCase22Vec 9 k) (SixCase22Flux θ) := by
  fin_cases k <;> simp [SixCase22Adj] at h <;>
    simp [SixCase22L,SixCase22R,SixCase22Gauge,SixCase22Vec,SixCase22Flux,dotVec,zeroVec] <;> try ring

lemma SixCase22EdgePhaseRow10 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase22Adj 10 k=true) :
    θ (SixCase22L 10) (SixCase22R k) + SixCase22Gauge θ (SixCase22L 10) - SixCase22Gauge θ (SixCase22R k) =
      dotVec (SixCase22Vec 10 k) (SixCase22Flux θ) := by
  fin_cases k <;> simp [SixCase22Adj] at h <;>
    simp [SixCase22L,SixCase22R,SixCase22Gauge,SixCase22Vec,SixCase22Flux,dotVec,zeroVec] <;> try ring

lemma SixCase22Edge_phase (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) (i : Fin 11) (j : Fin 12) (h : SixCase22Adj i j=true) :
    θ (SixCase22L i) (SixCase22R j) + SixCase22Gauge θ (SixCase22L i) - SixCase22Gauge θ (SixCase22R j) =
      dotVec (SixCase22Vec i j) (SixCase22Flux θ) := by
  fin_cases i
  · exact SixCase22EdgePhaseRow0 θ j h
  · exact SixCase22EdgePhaseRow1 θ j h
  · exact SixCase22EdgePhaseRow2 θ j h
  · exact SixCase22EdgePhaseRow3 θ j h
  · exact SixCase22EdgePhaseRow4 θ j h
  · exact SixCase22EdgePhaseRow5 θ j h
  · exact SixCase22EdgePhaseRow6 θ j h
  · exact SixCase22EdgePhaseRow7 θ j h
  · exact SixCase22EdgePhaseRow8 θ j h
  · exact SixCase22EdgePhaseRow9 θ j h
  · exact SixCase22EdgePhaseRow10 θ j h

lemma SixCase22Diag : ∀ i, SixCase22M i i = Entry.diag ((common SixCase22Adj i i).card : ℤ) := by
  intro i;fin_cases i <;> decide +kernel

lemma SixCase22OffRow0 : ∀ k, (0:Fin 11)≠k →
    (common SixCase22Adj (0:Fin 11) k=∅ ∧ SixCase22M (0:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase22Adj (0:Fin 11) k={j} ∧ SixCase22M (0:Fin 11) k=Entry.off (addVec (SixCase22Vec (0:Fin 11) j) (negVec (SixCase22Vec k j))) := by decide +kernel

lemma SixCase22OffRow1 : ∀ k, (1:Fin 11)≠k →
    (common SixCase22Adj (1:Fin 11) k=∅ ∧ SixCase22M (1:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase22Adj (1:Fin 11) k={j} ∧ SixCase22M (1:Fin 11) k=Entry.off (addVec (SixCase22Vec (1:Fin 11) j) (negVec (SixCase22Vec k j))) := by decide +kernel

lemma SixCase22OffRow2 : ∀ k, (2:Fin 11)≠k →
    (common SixCase22Adj (2:Fin 11) k=∅ ∧ SixCase22M (2:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase22Adj (2:Fin 11) k={j} ∧ SixCase22M (2:Fin 11) k=Entry.off (addVec (SixCase22Vec (2:Fin 11) j) (negVec (SixCase22Vec k j))) := by decide +kernel

lemma SixCase22OffRow3 : ∀ k, (3:Fin 11)≠k →
    (common SixCase22Adj (3:Fin 11) k=∅ ∧ SixCase22M (3:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase22Adj (3:Fin 11) k={j} ∧ SixCase22M (3:Fin 11) k=Entry.off (addVec (SixCase22Vec (3:Fin 11) j) (negVec (SixCase22Vec k j))) := by decide +kernel

lemma SixCase22OffRow4 : ∀ k, (4:Fin 11)≠k →
    (common SixCase22Adj (4:Fin 11) k=∅ ∧ SixCase22M (4:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase22Adj (4:Fin 11) k={j} ∧ SixCase22M (4:Fin 11) k=Entry.off (addVec (SixCase22Vec (4:Fin 11) j) (negVec (SixCase22Vec k j))) := by decide +kernel

lemma SixCase22OffRow5 : ∀ k, (5:Fin 11)≠k →
    (common SixCase22Adj (5:Fin 11) k=∅ ∧ SixCase22M (5:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase22Adj (5:Fin 11) k={j} ∧ SixCase22M (5:Fin 11) k=Entry.off (addVec (SixCase22Vec (5:Fin 11) j) (negVec (SixCase22Vec k j))) := by decide +kernel

lemma SixCase22OffRow6 : ∀ k, (6:Fin 11)≠k →
    (common SixCase22Adj (6:Fin 11) k=∅ ∧ SixCase22M (6:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase22Adj (6:Fin 11) k={j} ∧ SixCase22M (6:Fin 11) k=Entry.off (addVec (SixCase22Vec (6:Fin 11) j) (negVec (SixCase22Vec k j))) := by decide +kernel

lemma SixCase22OffRow7 : ∀ k, (7:Fin 11)≠k →
    (common SixCase22Adj (7:Fin 11) k=∅ ∧ SixCase22M (7:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase22Adj (7:Fin 11) k={j} ∧ SixCase22M (7:Fin 11) k=Entry.off (addVec (SixCase22Vec (7:Fin 11) j) (negVec (SixCase22Vec k j))) := by decide +kernel

lemma SixCase22OffRow8 : ∀ k, (8:Fin 11)≠k →
    (common SixCase22Adj (8:Fin 11) k=∅ ∧ SixCase22M (8:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase22Adj (8:Fin 11) k={j} ∧ SixCase22M (8:Fin 11) k=Entry.off (addVec (SixCase22Vec (8:Fin 11) j) (negVec (SixCase22Vec k j))) := by decide +kernel

lemma SixCase22OffRow9 : ∀ k, (9:Fin 11)≠k →
    (common SixCase22Adj (9:Fin 11) k=∅ ∧ SixCase22M (9:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase22Adj (9:Fin 11) k={j} ∧ SixCase22M (9:Fin 11) k=Entry.off (addVec (SixCase22Vec (9:Fin 11) j) (negVec (SixCase22Vec k j))) := by decide +kernel

lemma SixCase22OffRow10 : ∀ k, (10:Fin 11)≠k →
    (common SixCase22Adj (10:Fin 11) k=∅ ∧ SixCase22M (10:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase22Adj (10:Fin 11) k={j} ∧ SixCase22M (10:Fin 11) k=Entry.off (addVec (SixCase22Vec (10:Fin 11) j) (negVec (SixCase22Vec k j))) := by decide +kernel

lemma SixCase22Off : ∀ i k, i≠k →
    (common SixCase22Adj i k=∅ ∧ SixCase22M i k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase22Adj i k={j} ∧ SixCase22M i k=Entry.off (addVec (SixCase22Vec i j) (negVec (SixCase22Vec k j))) := by
  intro i
  fin_cases i
  · exact SixCase22OffRow0
  · exact SixCase22OffRow1
  · exact SixCase22OffRow2
  · exact SixCase22OffRow3
  · exact SixCase22OffRow4
  · exact SixCase22OffRow5
  · exact SixCase22OffRow6
  · exact SixCase22OffRow7
  · exact SixCase22OffRow8
  · exact SixCase22OffRow9
  · exact SixCase22OffRow10

lemma SixCase22NoDiag (i k : Fin 11) (d : ℤ) (h : SixCase22M i k=Entry.diag d) : i=k := by
  by_contra hn
  rcases SixCase22Off i k hn with ⟨_, hz⟩ | ⟨j,_,ho⟩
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


theorem SixCase22BoundFromPolys
    (up : UPoly) (cert : List CertRow)
    (detEq : detFuel 11 SixCase22M (List.finRange 11) 0 = up)
    (compEq : normUP up = normCert cert)
    (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) (hskew : ∀ u v, θ v u = -θ u v) :
    traceAbs (hamiltonian SixCase22H θ) ≤ traceAbs (hamiltonian SixCase22H fun _ _ => 0) := by
  rw [← OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1.traceAbs_gauge SixCase22H θ (SixCase22Gauge θ)]
  let B := codedB SixCase22Adj SixCase22Vec
  have hrew : ∀ φ : Fin 6 → ℝ, ∀ θ' : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
      (∀ u v, θ' v u = -θ' u v) →
      (∀ i j, SixCase22Adj i j = true → θ' (SixCase22L i) (SixCase22R j) = dotVec (SixCase22Vec i j) φ) →
      traceAbs (hamiltonian SixCase22H θ') = traceAbs (Matrix.fromBlocks (0 : Matrix (Fin 11) (Fin 11) ℂ) (B φ) (B φ)ᴴ (0 : Matrix (Fin 12) (Fin 12) ℂ)) := by
    intro φ θ' hsk' hph'
    apply traceAbs_reindex_eq SixCase22Equiv
    ext x y
    rcases x with i | j <;> rcases y with k | l
    · simp [Matrix.reindex_apply, Matrix.submatrix_apply, SixCase22Equiv, SixCase22V, hamiltonian, SixCase22Edge_LL]
    · change hamiltonian SixCase22H θ' ⟨SixCase22L i, SixCase22V_mem (Sum.inl i)⟩ ⟨SixCase22R l, SixCase22V_mem (Sum.inr l)⟩ = B φ i l
      simp only [hamiltonian, SixCase22Edge_LR, B,codedB,phaseEntry]
      split_ifs with h
      · rw [hph' i l h]
      · rfl
    · change hamiltonian SixCase22H θ' ⟨SixCase22R j, SixCase22V_mem (Sum.inr j)⟩ ⟨SixCase22L k, SixCase22V_mem (Sum.inl k)⟩ = star (B φ k j)
      simp only [hamiltonian, SixCase22Edge_RL, B,codedB,phaseEntry]
      split_ifs with h
      · rw [hsk' (SixCase22L k) (SixCase22R j), hph' k j h]
        exact sixScalarConjugate (dotVec (SixCase22Vec k j) φ)
      · simp
    · simp [Matrix.reindex_apply, Matrix.submatrix_apply, SixCase22Equiv, SixCase22V, hamiltonian, SixCase22Edge_RR]
  rw [hrew (SixCase22Flux θ) (fun u v => θ u v + SixCase22Gauge θ u - SixCase22Gauge θ v) (fun u v => by rw [hskew v u]; ring) (fun i j h => SixCase22Edge_phase θ i j h)]
  rw [hrew (fun _ => 0) (fun _ _ => 0) (fun _ _ => by ring) (fun i j _ => by simp [dotVec])]
  apply traceAbs_bipartite_le_of_det_le
  intro t ht
  have hd : ∀ φ : Fin 6 → ℝ, (Matrix.det ((1 : Matrix (Fin 11) (Fin 11) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B φ * (B φ)ᴴ))).re = evalUPR φ up (t ^ 2) := by
    intro φ
    have H := detFuel_eq_det (M := SixCase22M) (φ := φ) (u := ((t ^ 2 : ℝ) : ℂ)) (A := B φ * (B φ)ᴴ)
      (fun i => ⟨_, SixCase22Diag i⟩) SixCase22NoDiag
      (fun i k => BBH_eq SixCase22Adj SixCase22Vec SixCase22M SixCase22Diag SixCase22Off φ i k)
    rw [← H, detEq,evalUP_re]
  rw [hd (SixCase22Flux θ), hd (fun _ => 0)]
  exact evalUPR_le_cert (SixCase22Flux θ) up cert (t^2) (sq_nonneg t) compEq

end Astra2.BenzenoidSix
end
namespace Astra2.BenzenoidSix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
theorem SixCase22ActualBound
    (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (hskew : ∀ u v, θ v u = -θ u v) :
    traceAbs (hamiltonian SixCase22H θ) ≤ traceAbs (hamiltonian SixCase22H fun _ _=>0) := by
  apply SixCase22BoundFromPolys SixGap22UP SixGap22Cert _ SixGap22CompEq θ hskew
  have hm : SixCase22M=SixDet22M := rfl
  have hu : SixDet22UP=SixGap22UP := rfl
  rw [hm,←hu]
  exact SixDet22Eq

end Astra2.BenzenoidSix

section

namespace Astra2.BenzenoidSix
local instance BenzenoidSixGap32PartitionedV1LPDec : DecidableEq LPoly := lpDecEq

def SixGap32Row0 : LPoly := [(1,(0,0,0,0,0,0))]
def SixGap32CertRow0 : CertRow := ([],[])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap32CompRow0 :
    normGapLP SixGap32Row0 = normGapLP (compLP SixGap32CertRow0.1 SixGap32CertRow0.2) := by decide +kernel

def SixGap32Row1 : LPoly := [(28,(0,0,0,0,0,0))]
def SixGap32CertRow1 : CertRow := ([],[])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap32CompRow1 :
    normGapLP SixGap32Row1 = normGapLP (compLP SixGap32CertRow1.1 SixGap32CertRow1.2) := by decide +kernel

def SixGap32Row2 : LPoly := [(335,(0,0,0,0,0,0))]
def SixGap32CertRow2 : CertRow := ([],[])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap32CompRow2 :
    normGapLP SixGap32Row2 = normGapLP (compLP SixGap32CertRow2.1 SixGap32CertRow2.2) := by decide +kernel

def SixGap32Row3 : LPoly := [(1,(-1,0,0,0,0,0)),(1,(-1,0,0,0,1,0)),(1,(0,-1,0,0,0,0)),(1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,-1)),(2246,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(1,(0,0,0,1,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,0)),(1,(1,0,0,0,-1,0)),(1,(1,0,0,0,0,0))]
def SixGap32CertRow3 : CertRow := ([],[(2,(0,0,0,0,0,-1)),(2,(1,0,0,0,-1,0)),(2,(0,0,0,-1,0,0)),(2,(0,0,1,0,0,0)),(2,(0,-1,0,0,0,0)),(2,(-1,0,0,0,0,0))])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap32CompRow3 :
    normGapLP SixGap32Row3 = normGapLP (compLP SixGap32CertRow3.1 SixGap32CertRow3.2) := by decide +kernel

def SixGap32Row4 : LPoly := [(18,(-1,0,0,0,0,0)),(18,(-1,0,0,0,1,0)),(19,(0,-1,0,0,0,0)),(19,(0,0,-1,0,0,0)),(16,(0,0,0,-1,0,0)),(19,(0,0,0,0,0,-1)),(9299,(0,0,0,0,0,0)),(19,(0,0,0,0,0,1)),(16,(0,0,0,1,0,0)),(19,(0,0,1,0,0,0)),(19,(0,1,0,0,0,0)),(18,(1,0,0,0,-1,0)),(18,(1,0,0,0,0,0))]
def SixGap32CertRow4 : CertRow := ([],[(38,(0,0,0,0,0,-1)),(36,(1,0,0,0,-1,0)),(32,(0,0,0,-1,0,0)),(38,(0,0,1,0,0,0)),(38,(0,-1,0,0,0,0)),(36,(-1,0,0,0,0,0))])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap32CompRow4 :
    normGapLP SixGap32Row4 = normGapLP (compLP SixGap32CertRow4.1 SixGap32CertRow4.2) := by decide +kernel

def typedRowShape32_0 : LPoly := [(1,(-1,-1,0,0,0,0)),(1,(-1,0,0,-1,0,0)),(131,(-1,0,0,0,0,0)),(131,(-1,0,0,0,1,0)),(1,(-1,0,0,1,1,0)),(1,(-1,1,0,0,1,0)),(144,(0,-1,0,0,0,0)),(145,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(1,(0,0,-1,1,0,0)),(1,(0,0,0,-1,0,-1)),(103,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,0)),(145,(0,0,0,0,0,-1)),(24698,(0,0,0,0,0,0)),(145,(0,0,0,0,0,1)),(1,(0,0,0,0,1,0)),(103,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(1,(0,0,1,-1,0,0))]
def typedRowShape32_1 : LPoly := [(1,(0,0,1,0,0,-1)),(145,(0,0,1,0,0,0)),(144,(0,1,0,0,0,0)),(1,(1,-1,0,0,-1,0)),(1,(1,0,0,-1,-1,0)),(131,(1,0,0,0,-1,0)),(131,(1,0,0,0,0,0)),(1,(1,0,0,1,0,0)),(1,(1,1,0,0,0,0))]
def SixGap32Row5 : LPoly := (typedRowShape32_0++typedRowShape32_1)
def SixGap32CertRow5 : CertRow := ([],[(290,(0,0,0,0,0,-1)),(262,(1,0,0,0,-1,0)),(206,(0,0,0,-1,0,0)),(2,(0,0,0,-1,0,-1)),(2,(1,0,0,-1,-1,0)),(290,(0,0,1,0,0,0)),(2,(0,0,1,0,0,-1)),(2,(0,0,1,-1,0,0)),(288,(0,-1,0,0,0,0)),(2,(1,-1,0,0,-1,0)),(262,(-1,0,0,0,0,0)),(2,(0,0,0,0,-1,0)),(2,(-1,0,0,-1,0,0)),(2,(-1,-1,0,0,0,0))])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap32CompRow5 :
    normGapLP SixGap32Row5 = normGapLP (compLP SixGap32CertRow5.1 SixGap32CertRow5.2) := by decide +kernel

def typedRowShape32_2 : LPoly := [(14,(-1,-1,0,0,0,0)),(1,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,1,0)),(11,(-1,0,0,-1,0,0)),(1,(-1,0,0,0,0,-1)),(498,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1)),(1,(-1,0,0,0,1,-1)),(498,(-1,0,0,0,1,0)),(1,(-1,0,0,0,1,1)),(11,(-1,0,0,1,1,0)),(1,(-1,0,1,0,0,0)),(1,(-1,0,1,0,1,0)),(14,(-1,1,0,0,1,0)),(1,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,0,0)),(-1,(0,-1,0,0,-1,0)),(1,(0,-1,0,0,0,-1)),(562,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1))]
def typedRowShape32_3 : LPoly := [(1,(0,-1,0,1,0,0)),(1,(0,-1,1,0,0,0)),(574,(0,0,-1,0,0,0)),(15,(0,0,-1,0,0,1)),(12,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,0,1)),(-1,(0,0,0,-1,-1,0)),(12,(0,0,0,-1,0,-1)),(344,(0,0,0,-1,0,0)),(13,(0,0,0,0,-1,0)),(574,(0,0,0,0,0,-1)),(42331,(0,0,0,0,0,0)),(574,(0,0,0,0,0,1)),(13,(0,0,0,0,1,0)),(344,(0,0,0,1,0,0)),(12,(0,0,0,1,0,1)),(-1,(0,0,0,1,1,0)),(-1,(0,0,1,-1,0,-1)),(12,(0,0,1,-1,0,0)),(15,(0,0,1,0,0,-1))]
def typedRowShape32_4 : LPoly := [(574,(0,0,1,0,0,0)),(1,(0,1,-1,0,0,0)),(1,(0,1,0,-1,0,0)),(1,(0,1,0,0,0,-1)),(562,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(-1,(0,1,0,0,1,0)),(1,(0,1,0,1,0,0)),(1,(0,1,1,0,0,0)),(14,(1,-1,0,0,-1,0)),(1,(1,0,-1,0,-1,0)),(1,(1,0,-1,0,0,0)),(11,(1,0,0,-1,-1,0)),(1,(1,0,0,0,-1,-1)),(498,(1,0,0,0,-1,0)),(1,(1,0,0,0,-1,1)),(1,(1,0,0,0,0,-1)),(498,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1)),(11,(1,0,0,1,0,0))]
def typedRowShape32_5 : LPoly := [(1,(1,0,1,0,-1,0)),(1,(1,0,1,0,0,0)),(14,(1,1,0,0,0,0))]
def SixGap32Row6 : LPoly := ((typedRowShape32_2++typedRowShape32_3)++(typedRowShape32_4++typedRowShape32_5))
def typedRowShape32_6 : Residual := [(1148,(0,0,0,0,0,-1)),(2,(1,0,0,0,-1,1)),(992,(1,0,0,0,-1,0)),(2,(1,0,0,0,-1,-1)),(684,(0,0,0,-1,0,0)),(24,(0,0,0,-1,0,-1)),(22,(1,0,0,-1,-1,0)),(2,(-1,0,1,0,1,0)),(1148,(0,0,1,0,0,0)),(26,(0,0,1,0,0,-1)),(2,(1,0,1,0,-1,0)),(24,(0,0,1,-1,0,0)),(2,(0,-1,-1,0,0,0)),(2,(0,-1,0,1,0,0)),(2,(0,-1,0,0,0,1)),(1124,(0,-1,0,0,0,0)),(2,(0,-1,0,0,0,-1)),(24,(1,-1,0,0,-1,0)),(2,(0,-1,0,-1,0,0)),(2,(0,-1,1,0,0,0))]
def typedRowShape32_7 : Residual := [(2,(-1,0,-1,0,0,0)),(2,(-1,0,0,0,0,1)),(992,(-1,0,0,0,0,0)),(2,(-1,0,0,0,0,-1)),(26,(0,0,0,0,-1,0)),(18,(-1,0,0,-1,0,0)),(2,(-1,0,1,0,0,0)),(28,(-1,-1,0,0,0,0))]
def SixGap32CertRow6 : CertRow := ([(2,(0,0,0,-1,0,0),(0,0,1,0,0,-1)),(2,(1,0,0,0,-1,0),(-1,0,0,-1,0,0)),(2,(1,-1,0,0,-1,0),(-1,0,0,0,0,0))],(typedRowShape32_6++typedRowShape32_7))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap32CompRow6 :
    normGapLP SixGap32Row6 = normGapLP (compLP SixGap32CertRow6.1 SixGap32CertRow6.2) := by decide +kernel

def typedRowShape32_8 : LPoly := [(1,(-1,-1,0,-1,0,0)),(73,(-1,-1,0,0,0,0)),(10,(-1,0,-1,0,0,0)),(9,(-1,0,-1,0,1,0)),(1,(-1,0,-1,1,1,0)),(1,(-1,0,0,-1,0,-1)),(46,(-1,0,0,-1,0,0)),(9,(-1,0,0,0,0,-1)),(1063,(-1,0,0,0,0,0)),(9,(-1,0,0,0,0,1)),(10,(-1,0,0,0,1,-1)),(1063,(-1,0,0,0,1,0)),(10,(-1,0,0,0,1,1)),(46,(-1,0,0,1,1,0)),(1,(-1,0,0,1,1,1)),(1,(-1,0,1,-1,0,0)),(10,(-1,0,1,0,0,0)),(9,(-1,0,1,0,1,0)),(73,(-1,1,0,0,1,0)),(1,(-1,1,0,1,1,0))]
def typedRowShape32_9 : LPoly := [(10,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,-1,0)),(8,(0,-1,0,-1,0,0)),(-11,(0,-1,0,0,-1,0)),(10,(0,-1,0,0,0,-1)),(1216,(0,-1,0,0,0,0)),(10,(0,-1,0,0,0,1)),(8,(0,-1,0,1,0,0)),(10,(0,-1,1,0,0,0)),(1267,(0,0,-1,0,0,0)),(84,(0,0,-1,0,0,1)),(53,(0,0,-1,1,0,0)),(-10,(0,0,-1,1,0,1)),(-8,(0,0,0,-1,-1,0)),(53,(0,0,0,-1,0,-1)),(641,(0,0,0,-1,0,0)),(63,(0,0,0,0,-1,0)),(1267,(0,0,0,0,0,-1)),(45914,(0,0,0,0,0,0)),(1267,(0,0,0,0,0,1))]
def typedRowShape32_10 : LPoly := [(63,(0,0,0,0,1,0)),(641,(0,0,0,1,0,0)),(53,(0,0,0,1,0,1)),(-8,(0,0,0,1,1,0)),(-10,(0,0,1,-1,0,-1)),(53,(0,0,1,-1,0,0)),(84,(0,0,1,0,0,-1)),(1267,(0,0,1,0,0,0)),(10,(0,1,-1,0,0,0)),(8,(0,1,0,-1,0,0)),(10,(0,1,0,0,0,-1)),(1216,(0,1,0,0,0,0)),(10,(0,1,0,0,0,1)),(-11,(0,1,0,0,1,0)),(8,(0,1,0,1,0,0)),(1,(0,1,0,1,1,0)),(10,(0,1,1,0,0,0)),(1,(1,-1,0,-1,-1,0)),(73,(1,-1,0,0,-1,0)),(9,(1,0,-1,0,-1,0))]
def typedRowShape32_11 : LPoly := [(10,(1,0,-1,0,0,0)),(1,(1,0,-1,1,0,0)),(1,(1,0,0,-1,-1,-1)),(46,(1,0,0,-1,-1,0)),(10,(1,0,0,0,-1,-1)),(1063,(1,0,0,0,-1,0)),(10,(1,0,0,0,-1,1)),(9,(1,0,0,0,0,-1)),(1063,(1,0,0,0,0,0)),(9,(1,0,0,0,0,1)),(46,(1,0,0,1,0,0)),(1,(1,0,0,1,0,1)),(1,(1,0,1,-1,-1,0)),(9,(1,0,1,0,-1,0)),(10,(1,0,1,0,0,0)),(73,(1,1,0,0,0,0)),(1,(1,1,0,1,0,0))]
def SixGap32Row7 : LPoly := ((typedRowShape32_8++typedRowShape32_9)++(typedRowShape32_10++typedRowShape32_11))
def typedRowShape32_12 : Residual := [(2534,(0,0,0,0,0,-1)),(20,(1,0,0,0,-1,1)),(2082,(1,0,0,0,-1,0)),(20,(1,0,0,0,-1,-1)),(1242,(0,0,0,-1,0,0)),(106,(0,0,0,-1,0,-1)),(60,(1,0,0,-1,-1,0)),(2,(1,0,0,-1,-1,-1)),(18,(-1,0,1,0,1,0)),(2534,(0,0,1,0,0,0)),(128,(0,0,1,0,0,-1)),(18,(1,0,1,0,-1,0)),(106,(0,0,1,-1,0,0)),(2,(1,0,1,-1,-1,0)),(20,(0,-1,-1,0,0,0)),(16,(0,-1,0,1,0,0)),(20,(0,-1,0,0,0,1)),(2432,(0,-1,0,0,0,0)),(20,(0,-1,0,0,0,-1)),(146,(1,-1,0,0,-1,0))]
def typedRowShape32_13 : Residual := [(16,(0,-1,0,-1,0,0)),(2,(1,-1,0,-1,-1,0)),(20,(0,-1,1,0,0,0)),(20,(-1,0,-1,0,0,0)),(18,(-1,0,0,0,0,1)),(2094,(-1,0,0,0,0,0)),(18,(-1,0,0,0,0,-1)),(126,(0,0,0,0,-1,0)),(92,(-1,0,0,-1,0,0)),(2,(-1,0,0,-1,0,-1)),(20,(-1,0,1,0,0,0)),(2,(-1,0,1,-1,0,0)),(102,(-1,-1,0,0,0,0)),(2,(-1,-1,0,-1,0,0)),(2,(0,-1,0,-1,-1,0))]
def SixGap32CertRow7 : CertRow := ([(20,(0,0,0,-1,0,0),(0,0,1,0,0,-1)),(16,(1,0,0,-1,-1,0),(-1,0,0,0,0,0)),(22,(1,0,0,0,-1,0),(-1,-1,0,0,0,0))],(typedRowShape32_12++typedRowShape32_13))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap32CompRow7 :
    normGapLP SixGap32Row7 = normGapLP (compLP SixGap32CertRow7.1 SixGap32CertRow7.2) := by decide +kernel

def typedRowShape32_14 : LPoly := [(1,(-1,-1,-1,0,0,0)),(7,(-1,-1,0,-1,0,0)),(1,(-1,-1,0,0,0,-1)),(178,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,0,1)),(1,(-1,-1,1,0,0,0)),(36,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,0,1)),(29,(-1,0,-1,0,1,0)),(1,(-1,0,-1,0,1,1)),(7,(-1,0,-1,1,1,0)),(-1,(-1,0,-1,1,1,1)),(7,(-1,0,0,-1,0,-1)),(91,(-1,0,0,-1,0,0)),(29,(-1,0,0,0,0,-1)),(1270,(-1,0,0,0,0,0)),(29,(-1,0,0,0,0,1)),(36,(-1,0,0,0,1,-1)),(1270,(-1,0,0,0,1,0)),(36,(-1,0,0,0,1,1))]
def typedRowShape32_15 : LPoly := [(91,(-1,0,0,1,1,0)),(7,(-1,0,0,1,1,1)),(-1,(-1,0,1,-1,0,-1)),(7,(-1,0,1,-1,0,0)),(1,(-1,0,1,0,0,-1)),(36,(-1,0,1,0,0,0)),(1,(-1,0,1,0,1,-1)),(29,(-1,0,1,0,1,0)),(1,(-1,1,-1,0,1,0)),(1,(-1,1,0,0,1,-1)),(178,(-1,1,0,0,1,0)),(1,(-1,1,0,0,1,1)),(7,(-1,1,0,1,1,0)),(1,(-1,1,1,0,1,0)),(35,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1)),(1,(0,-1,-1,1,0,0)),(7,(0,-1,0,-1,-1,0)),(1,(0,-1,0,-1,0,-1)),(23,(0,-1,0,-1,0,0))]
def typedRowShape32_16 : LPoly := [(-41,(0,-1,0,0,-1,0)),(35,(0,-1,0,0,0,-1)),(1462,(0,-1,0,0,0,0)),(35,(0,-1,0,0,0,1)),(23,(0,-1,0,1,0,0)),(1,(0,-1,0,1,0,1)),(1,(0,-1,1,-1,0,0)),(1,(0,-1,1,0,0,-1)),(35,(0,-1,1,0,0,0)),(1,(0,0,-1,0,-1,0)),(1555,(0,0,-1,0,0,0)),(220,(0,0,-1,0,0,1)),(1,(0,0,-1,0,1,0)),(108,(0,0,-1,1,0,0)),(-33,(0,0,-1,1,0,1)),(-1,(0,0,-1,1,1,0)),(-1,(0,0,0,-1,-1,-1)),(-22,(0,0,0,-1,-1,0)),(108,(0,0,0,-1,0,-1)),(668,(0,0,0,-1,0,0))]
def typedRowShape32_17 : LPoly := [(1,(0,0,0,0,-1,-1)),(143,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1)),(1555,(0,0,0,0,0,-1)),(30047,(0,0,0,0,0,0)),(1555,(0,0,0,0,0,1)),(1,(0,0,0,0,1,-1)),(143,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(668,(0,0,0,1,0,0)),(108,(0,0,0,1,0,1)),(-22,(0,0,0,1,1,0)),(-1,(0,0,0,1,1,1)),(-1,(0,0,1,-1,-1,0)),(-33,(0,0,1,-1,0,-1)),(108,(0,0,1,-1,0,0)),(1,(0,0,1,0,-1,0)),(220,(0,0,1,0,0,-1)),(1555,(0,0,1,0,0,0)),(1,(0,0,1,0,1,0))]
def typedRowShape32_18 : LPoly := [(35,(0,1,-1,0,0,0)),(1,(0,1,-1,0,0,1)),(1,(0,1,-1,1,0,0)),(1,(0,1,0,-1,0,-1)),(23,(0,1,0,-1,0,0)),(35,(0,1,0,0,0,-1)),(1462,(0,1,0,0,0,0)),(35,(0,1,0,0,0,1)),(-41,(0,1,0,0,1,0)),(23,(0,1,0,1,0,0)),(1,(0,1,0,1,0,1)),(7,(0,1,0,1,1,0)),(1,(0,1,1,-1,0,0)),(1,(0,1,1,0,0,-1)),(35,(0,1,1,0,0,0)),(1,(1,-1,-1,0,-1,0)),(7,(1,-1,0,-1,-1,0)),(1,(1,-1,0,0,-1,-1)),(178,(1,-1,0,0,-1,0)),(1,(1,-1,0,0,-1,1))]
def typedRowShape32_19 : LPoly := [(1,(1,-1,1,0,-1,0)),(29,(1,0,-1,0,-1,0)),(1,(1,0,-1,0,-1,1)),(36,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(7,(1,0,-1,1,0,0)),(-1,(1,0,-1,1,0,1)),(7,(1,0,0,-1,-1,-1)),(91,(1,0,0,-1,-1,0)),(36,(1,0,0,0,-1,-1)),(1270,(1,0,0,0,-1,0)),(36,(1,0,0,0,-1,1)),(29,(1,0,0,0,0,-1)),(1270,(1,0,0,0,0,0)),(29,(1,0,0,0,0,1)),(91,(1,0,0,1,0,0)),(7,(1,0,0,1,0,1)),(-1,(1,0,1,-1,-1,-1)),(7,(1,0,1,-1,-1,0)),(1,(1,0,1,0,-1,-1))]
def typedRowShape32_20 : LPoly := [(29,(1,0,1,0,-1,0)),(1,(1,0,1,0,0,-1)),(36,(1,0,1,0,0,0)),(1,(1,1,-1,0,0,0)),(1,(1,1,0,0,0,-1)),(178,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(7,(1,1,0,1,0,0)),(1,(1,1,1,0,0,0))]
def SixGap32Row8 : LPoly := ((typedRowShape32_14++(typedRowShape32_15++typedRowShape32_16))++((typedRowShape32_17++typedRowShape32_18)++(typedRowShape32_19++typedRowShape32_20)))
def typedRowShape32_21 : Residual := [(3110,(0,0,0,0,0,-1)),(72,(1,0,0,0,-1,1)),(2376,(1,0,0,0,-1,0)),(64,(1,0,0,0,-1,-1)),(1204,(0,0,0,-1,0,0)),(212,(0,0,0,-1,0,-1)),(90,(1,0,0,-1,-1,0)),(14,(1,0,0,-1,-1,-1)),(58,(-1,0,1,0,1,0)),(2,(-1,0,1,0,1,-1)),(3110,(0,0,1,0,0,0)),(308,(0,0,1,0,0,-1)),(58,(1,0,1,0,-1,0)),(2,(1,0,1,0,-1,-1)),(212,(0,0,1,-1,0,0)),(14,(1,0,1,-1,-1,0)),(2,(0,-1,-1,1,0,0)),(2,(0,-1,-1,0,0,1)),(70,(0,-1,-1,0,0,0)),(2,(1,-1,-1,0,-1,0))]
def typedRowShape32_22 : Residual := [(2,(0,-1,0,1,0,1)),(46,(0,-1,0,1,0,0)),(70,(0,-1,0,0,0,1)),(2924,(0,-1,0,0,0,0)),(70,(0,-1,0,0,0,-1)),(2,(1,-1,0,0,-1,1)),(356,(1,-1,0,0,-1,0)),(2,(1,-1,0,0,-1,-1)),(46,(0,-1,0,-1,0,0)),(2,(0,-1,0,-1,0,-1)),(14,(1,-1,0,-1,-1,0)),(70,(0,-1,1,0,0,0)),(2,(0,-1,1,0,0,-1)),(2,(1,-1,1,0,-1,0)),(2,(0,-1,1,-1,0,0)),(2,(-1,0,-1,0,0,1)),(72,(-1,0,-1,0,0,0)),(2,(0,0,-1,0,-1,0)),(58,(-1,0,0,0,0,1)),(2452,(-1,0,0,0,0,0))]
def typedRowShape32_23 : Residual := [(58,(-1,0,0,0,0,-1)),(2,(0,0,0,0,-1,1)),(286,(0,0,0,0,-1,0)),(2,(0,0,0,0,-1,-1)),(178,(-1,0,0,-1,0,0)),(14,(-1,0,0,-1,0,-1)),(64,(-1,0,1,0,0,0)),(2,(-1,0,1,0,0,-1)),(2,(0,0,1,0,-1,0)),(14,(-1,0,1,-1,0,0)),(2,(-1,-1,-1,0,0,0)),(2,(-1,-1,0,0,0,1)),(192,(-1,-1,0,0,0,0)),(2,(-1,-1,0,0,0,-1)),(14,(-1,-1,0,-1,0,0)),(14,(0,-1,0,-1,-1,0)),(2,(-1,-1,1,0,0,0))]
def SixGap32CertRow8 : CertRow := ([(66,(0,0,0,-1,0,0),(0,0,1,0,0,-1)),(2,(1,0,0,0,-1,-1),(0,0,1,-1,0,0)),(44,(1,0,0,-1,-1,0),(-1,0,0,0,0,0)),(2,(1,0,0,0,-1,-1),(-1,0,0,-1,0,0)),(2,(0,0,0,-1,0,-1),(-1,0,1,0,0,0)),(2,(1,0,0,-1,-1,0),(-1,0,1,0,0,0)),(82,(1,0,0,0,-1,0),(-1,-1,0,0,0,0))],(typedRowShape32_21++(typedRowShape32_22++typedRowShape32_23)))
def typedRowShape32_24 : LPoly := [(1,(-1,-1,-1,0,0,0)),(7,(-1,-1,0,-1,0,0)),(1,(-1,-1,0,0,0,-1)),(178,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,0,1)),(1,(-1,-1,1,0,0,0)),(36,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,0,1)),(29,(-1,0,-1,0,1,0)),(1,(-1,0,-1,0,1,1)),(7,(-1,0,-1,1,1,0)),(-1,(-1,0,-1,1,1,1)),(7,(-1,0,0,-1,0,-1)),(91,(-1,0,0,-1,0,0)),(29,(-1,0,0,0,0,-1)),(1270,(-1,0,0,0,0,0)),(29,(-1,0,0,0,0,1)),(36,(-1,0,0,0,1,-1)),(1270,(-1,0,0,0,1,0)),(36,(-1,0,0,0,1,1))]
def typedRowShape32_25 : LPoly := [(91,(-1,0,0,1,1,0)),(7,(-1,0,0,1,1,1)),(-1,(-1,0,1,-1,0,-1)),(7,(-1,0,1,-1,0,0)),(1,(-1,0,1,0,0,-1)),(36,(-1,0,1,0,0,0)),(1,(-1,0,1,0,1,-1)),(29,(-1,0,1,0,1,0)),(1,(-1,1,-1,0,1,0)),(1,(-1,1,0,0,1,-1)),(178,(-1,1,0,0,1,0)),(1,(-1,1,0,0,1,1))]
def SixPartition32R8PLLRaw : LPoly := (typedRowShape32_24++typedRowShape32_25)
def typedRowShape32_26 : LPoly := [(1,(1,-1,0,0,-1,-1)),(178,(1,-1,0,0,-1,0)),(1,(1,-1,0,0,-1,1)),(1,(1,-1,1,0,-1,0)),(29,(1,0,-1,0,-1,0)),(1,(1,0,-1,0,-1,1)),(36,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(7,(1,0,-1,1,0,0)),(-1,(1,0,-1,1,0,1)),(7,(1,0,0,-1,-1,-1)),(91,(1,0,0,-1,-1,0)),(36,(1,0,0,0,-1,-1)),(1270,(1,0,0,0,-1,0)),(36,(1,0,0,0,-1,1)),(29,(1,0,0,0,0,-1)),(1270,(1,0,0,0,0,0)),(29,(1,0,0,0,0,1)),(91,(1,0,0,1,0,0)),(7,(1,0,0,1,0,1))]
def typedRowShape32_27 : LPoly := [(-1,(1,0,1,-1,-1,-1)),(7,(1,0,1,-1,-1,0)),(1,(1,0,1,0,-1,-1)),(29,(1,0,1,0,-1,0)),(1,(1,0,1,0,0,-1)),(36,(1,0,1,0,0,0)),(1,(1,1,-1,0,0,0)),(1,(1,1,0,0,0,-1)),(178,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(7,(1,1,0,1,0,0)),(1,(1,1,1,0,0,0))]
def SixPartition32R8PLLVal : LPoly := (typedRowShape32_26++typedRowShape32_27)

def typedRowShape32_28 : LPoly := [(7,(-1,1,0,1,1,0)),(1,(-1,1,1,0,1,0)),(35,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1)),(1,(0,-1,-1,1,0,0)),(7,(0,-1,0,-1,-1,0)),(1,(0,-1,0,-1,0,-1)),(23,(0,-1,0,-1,0,0)),(-41,(0,-1,0,0,-1,0)),(35,(0,-1,0,0,0,-1)),(1462,(0,-1,0,0,0,0)),(35,(0,-1,0,0,0,1)),(23,(0,-1,0,1,0,0)),(1,(0,-1,0,1,0,1)),(1,(0,-1,1,-1,0,0)),(1,(0,-1,1,0,0,-1)),(35,(0,-1,1,0,0,0)),(1,(0,0,-1,0,-1,0)),(1555,(0,0,-1,0,0,0)),(220,(0,0,-1,0,0,1))]
def typedRowShape32_29 : LPoly := [(1,(0,0,-1,0,1,0)),(108,(0,0,-1,1,0,0)),(-33,(0,0,-1,1,0,1)),(-1,(0,0,-1,1,1,0)),(-1,(0,0,0,-1,-1,-1)),(-22,(0,0,0,-1,-1,0)),(108,(0,0,0,-1,0,-1)),(668,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,-1)),(143,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1)),(1555,(0,0,0,0,0,-1))]
def SixPartition32R8PLRRaw : LPoly := (typedRowShape32_28++typedRowShape32_29)
def typedRowShape32_30 : LPoly := [(1555,(0,0,0,0,0,1)),(1,(0,0,0,0,1,-1)),(143,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(668,(0,0,0,1,0,0)),(108,(0,0,0,1,0,1)),(-22,(0,0,0,1,1,0)),(-1,(0,0,0,1,1,1)),(-1,(0,0,1,-1,-1,0)),(-33,(0,0,1,-1,0,-1)),(108,(0,0,1,-1,0,0)),(1,(0,0,1,0,-1,0)),(220,(0,0,1,0,0,-1)),(1555,(0,0,1,0,0,0)),(1,(0,0,1,0,1,0)),(35,(0,1,-1,0,0,0)),(1,(0,1,-1,0,0,1)),(1,(0,1,-1,1,0,0)),(1,(0,1,0,-1,0,-1)),(23,(0,1,0,-1,0,0))]
def typedRowShape32_31 : LPoly := [(35,(0,1,0,0,0,-1)),(1462,(0,1,0,0,0,0)),(35,(0,1,0,0,0,1)),(-41,(0,1,0,0,1,0)),(23,(0,1,0,1,0,0)),(1,(0,1,0,1,0,1)),(7,(0,1,0,1,1,0)),(1,(0,1,1,-1,0,0)),(1,(0,1,1,0,0,-1)),(35,(0,1,1,0,0,0)),(1,(1,-1,-1,0,-1,0)),(7,(1,-1,0,-1,-1,0))]
def SixPartition32R8PLRVal : LPoly := (typedRowShape32_30++typedRowShape32_31)

def SixPartition32R8PLRaw : LPoly := SixPartition32R8PLLRaw++SixPartition32R8PLRRaw
def typedRowShape32_32 : LPoly := [(1555,(0,0,0,0,0,1)),(1,(0,0,0,0,1,-1)),(143,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(668,(0,0,0,1,0,0)),(108,(0,0,0,1,0,1)),(-22,(0,0,0,1,1,0)),(-1,(0,0,0,1,1,1)),(-1,(0,0,1,-1,-1,0)),(-33,(0,0,1,-1,0,-1)),(108,(0,0,1,-1,0,0)),(1,(0,0,1,0,-1,0)),(220,(0,0,1,0,0,-1)),(1555,(0,0,1,0,0,0)),(1,(0,0,1,0,1,0)),(35,(0,1,-1,0,0,0)),(1,(0,1,-1,0,0,1)),(1,(0,1,-1,1,0,0)),(1,(0,1,0,-1,0,-1)),(23,(0,1,0,-1,0,0))]
def typedRowShape32_33 : LPoly := [(35,(0,1,0,0,0,-1)),(1462,(0,1,0,0,0,0)),(35,(0,1,0,0,0,1)),(-41,(0,1,0,0,1,0)),(23,(0,1,0,1,0,0)),(1,(0,1,0,1,0,1)),(7,(0,1,0,1,1,0)),(1,(0,1,1,-1,0,0)),(1,(0,1,1,0,0,-1)),(35,(0,1,1,0,0,0)),(1,(1,-1,-1,0,-1,0)),(7,(1,-1,0,-1,-1,0)),(1,(1,-1,0,0,-1,-1)),(178,(1,-1,0,0,-1,0)),(1,(1,-1,0,0,-1,1)),(1,(1,-1,1,0,-1,0)),(29,(1,0,-1,0,-1,0)),(1,(1,0,-1,0,-1,1)),(36,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1))]
def typedRowShape32_34 : LPoly := [(7,(1,0,-1,1,0,0)),(-1,(1,0,-1,1,0,1)),(7,(1,0,0,-1,-1,-1)),(91,(1,0,0,-1,-1,0)),(36,(1,0,0,0,-1,-1)),(1270,(1,0,0,0,-1,0)),(36,(1,0,0,0,-1,1)),(29,(1,0,0,0,0,-1)),(1270,(1,0,0,0,0,0)),(29,(1,0,0,0,0,1)),(91,(1,0,0,1,0,0)),(7,(1,0,0,1,0,1)),(-1,(1,0,1,-1,-1,-1)),(7,(1,0,1,-1,-1,0)),(1,(1,0,1,0,-1,-1)),(29,(1,0,1,0,-1,0)),(1,(1,0,1,0,0,-1)),(36,(1,0,1,0,0,0)),(1,(1,1,-1,0,0,0)),(1,(1,1,0,0,0,-1))]
def typedRowShape32_35 : LPoly := [(178,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(7,(1,1,0,1,0,0)),(1,(1,1,1,0,0,0))]
def SixPartition32R8PLVal : LPoly := ((typedRowShape32_32++typedRowShape32_33)++(typedRowShape32_34++typedRowShape32_35))

def typedRowShape32_36 : LPoly := [(30047,(0,0,0,0,0,0)),(1555,(0,0,0,0,0,1)),(1,(0,0,0,0,1,-1)),(143,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(668,(0,0,0,1,0,0)),(108,(0,0,0,1,0,1)),(-22,(0,0,0,1,1,0)),(-1,(0,0,0,1,1,1)),(-1,(0,0,1,-1,-1,0)),(-33,(0,0,1,-1,0,-1)),(108,(0,0,1,-1,0,0)),(1,(0,0,1,0,-1,0)),(220,(0,0,1,0,0,-1)),(1555,(0,0,1,0,0,0)),(1,(0,0,1,0,1,0)),(35,(0,1,-1,0,0,0)),(1,(0,1,-1,0,0,1)),(1,(0,1,-1,1,0,0)),(1,(0,1,0,-1,0,-1))]
def typedRowShape32_37 : LPoly := [(23,(0,1,0,-1,0,0)),(35,(0,1,0,0,0,-1)),(1462,(0,1,0,0,0,0)),(35,(0,1,0,0,0,1)),(-41,(0,1,0,0,1,0)),(23,(0,1,0,1,0,0)),(1,(0,1,0,1,0,1)),(7,(0,1,0,1,1,0)),(1,(0,1,1,-1,0,0)),(1,(0,1,1,0,0,-1)),(35,(0,1,1,0,0,0)),(1,(1,-1,-1,0,-1,0))]
def SixPartition32R8PRLRaw : LPoly := (typedRowShape32_36++typedRowShape32_37)
def typedRowShape32_38 : LPoly := [(1555,(0,0,0,0,0,1)),(1,(0,0,0,0,1,-1)),(143,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(668,(0,0,0,1,0,0)),(108,(0,0,0,1,0,1)),(-22,(0,0,0,1,1,0)),(-1,(0,0,0,1,1,1)),(-1,(0,0,1,-1,-1,0)),(-33,(0,0,1,-1,0,-1)),(108,(0,0,1,-1,0,0)),(1,(0,0,1,0,-1,0)),(220,(0,0,1,0,0,-1)),(1555,(0,0,1,0,0,0)),(1,(0,0,1,0,1,0)),(35,(0,1,-1,0,0,0)),(1,(0,1,-1,0,0,1)),(1,(0,1,-1,1,0,0)),(1,(0,1,0,-1,0,-1)),(23,(0,1,0,-1,0,0))]
def typedRowShape32_39 : LPoly := [(35,(0,1,0,0,0,-1)),(1462,(0,1,0,0,0,0)),(35,(0,1,0,0,0,1)),(-41,(0,1,0,0,1,0)),(23,(0,1,0,1,0,0)),(1,(0,1,0,1,0,1)),(7,(0,1,0,1,1,0)),(1,(0,1,1,-1,0,0)),(1,(0,1,1,0,0,-1)),(35,(0,1,1,0,0,0)),(1,(1,-1,-1,0,-1,0))]
def SixPartition32R8PRLVal : LPoly := (typedRowShape32_38++typedRowShape32_39)

def SixPartition32R8PRRLRaw : LPoly := [(7,(1,-1,0,-1,-1,0)),(1,(1,-1,0,0,-1,-1)),(178,(1,-1,0,0,-1,0)),(1,(1,-1,0,0,-1,1)),(1,(1,-1,1,0,-1,0)),(29,(1,0,-1,0,-1,0)),(1,(1,0,-1,0,-1,1)),(36,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(7,(1,0,-1,1,0,0)),(-1,(1,0,-1,1,0,1)),(7,(1,0,0,-1,-1,-1)),(91,(1,0,0,-1,-1,0)),(36,(1,0,0,0,-1,-1)),(1270,(1,0,0,0,-1,0)),(36,(1,0,0,0,-1,1))]
def SixPartition32R8PRRLVal : LPoly := [(7,(1,-1,0,-1,-1,0)),(1,(1,-1,0,0,-1,-1)),(178,(1,-1,0,0,-1,0)),(1,(1,-1,0,0,-1,1)),(1,(1,-1,1,0,-1,0)),(29,(1,0,-1,0,-1,0)),(1,(1,0,-1,0,-1,1)),(36,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(7,(1,0,-1,1,0,0)),(-1,(1,0,-1,1,0,1)),(7,(1,0,0,-1,-1,-1)),(91,(1,0,0,-1,-1,0)),(36,(1,0,0,0,-1,-1)),(1270,(1,0,0,0,-1,0)),(36,(1,0,0,0,-1,1))]

def SixPartition32R8PRRRRaw : LPoly := [(29,(1,0,0,0,0,-1)),(1270,(1,0,0,0,0,0)),(29,(1,0,0,0,0,1)),(91,(1,0,0,1,0,0)),(7,(1,0,0,1,0,1)),(-1,(1,0,1,-1,-1,-1)),(7,(1,0,1,-1,-1,0)),(1,(1,0,1,0,-1,-1)),(29,(1,0,1,0,-1,0)),(1,(1,0,1,0,0,-1)),(36,(1,0,1,0,0,0)),(1,(1,1,-1,0,0,0)),(1,(1,1,0,0,0,-1)),(178,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(7,(1,1,0,1,0,0)),(1,(1,1,1,0,0,0))]
def SixPartition32R8PRRRVal : LPoly := [(29,(1,0,0,0,0,-1)),(1270,(1,0,0,0,0,0)),(29,(1,0,0,0,0,1)),(91,(1,0,0,1,0,0)),(7,(1,0,0,1,0,1)),(-1,(1,0,1,-1,-1,-1)),(7,(1,0,1,-1,-1,0)),(1,(1,0,1,0,-1,-1)),(29,(1,0,1,0,-1,0)),(1,(1,0,1,0,0,-1)),(36,(1,0,1,0,0,0)),(1,(1,1,-1,0,0,0)),(1,(1,1,0,0,0,-1)),(178,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(7,(1,1,0,1,0,0)),(1,(1,1,1,0,0,0))]

def SixPartition32R8PRRRaw : LPoly := SixPartition32R8PRRLRaw++SixPartition32R8PRRRRaw
def typedRowShape32_40 : LPoly := [(7,(1,-1,0,-1,-1,0)),(1,(1,-1,0,0,-1,-1)),(178,(1,-1,0,0,-1,0)),(1,(1,-1,0,0,-1,1)),(1,(1,-1,1,0,-1,0)),(29,(1,0,-1,0,-1,0)),(1,(1,0,-1,0,-1,1)),(36,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(7,(1,0,-1,1,0,0)),(-1,(1,0,-1,1,0,1)),(7,(1,0,0,-1,-1,-1)),(91,(1,0,0,-1,-1,0)),(36,(1,0,0,0,-1,-1)),(1270,(1,0,0,0,-1,0)),(36,(1,0,0,0,-1,1)),(29,(1,0,0,0,0,-1)),(1270,(1,0,0,0,0,0)),(29,(1,0,0,0,0,1)),(91,(1,0,0,1,0,0))]
def typedRowShape32_41 : LPoly := [(7,(1,0,0,1,0,1)),(-1,(1,0,1,-1,-1,-1)),(7,(1,0,1,-1,-1,0)),(1,(1,0,1,0,-1,-1)),(29,(1,0,1,0,-1,0)),(1,(1,0,1,0,0,-1)),(36,(1,0,1,0,0,0)),(1,(1,1,-1,0,0,0)),(1,(1,1,0,0,0,-1)),(178,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(7,(1,1,0,1,0,0)),(1,(1,1,1,0,0,0))]
def SixPartition32R8PRRVal : LPoly := (typedRowShape32_40++typedRowShape32_41)

def SixPartition32R8PRRaw : LPoly := SixPartition32R8PRLRaw++SixPartition32R8PRRRaw
def typedRowShape32_42 : LPoly := [(1555,(0,0,0,0,0,1)),(1,(0,0,0,0,1,-1)),(143,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(668,(0,0,0,1,0,0)),(108,(0,0,0,1,0,1)),(-22,(0,0,0,1,1,0)),(-1,(0,0,0,1,1,1)),(-1,(0,0,1,-1,-1,0)),(-33,(0,0,1,-1,0,-1)),(108,(0,0,1,-1,0,0)),(1,(0,0,1,0,-1,0)),(220,(0,0,1,0,0,-1)),(1555,(0,0,1,0,0,0)),(1,(0,0,1,0,1,0)),(35,(0,1,-1,0,0,0)),(1,(0,1,-1,0,0,1)),(1,(0,1,-1,1,0,0)),(1,(0,1,0,-1,0,-1)),(23,(0,1,0,-1,0,0))]
def typedRowShape32_43 : LPoly := [(35,(0,1,0,0,0,-1)),(1462,(0,1,0,0,0,0)),(35,(0,1,0,0,0,1)),(-41,(0,1,0,0,1,0)),(23,(0,1,0,1,0,0)),(1,(0,1,0,1,0,1)),(7,(0,1,0,1,1,0)),(1,(0,1,1,-1,0,0)),(1,(0,1,1,0,0,-1)),(35,(0,1,1,0,0,0)),(1,(1,-1,-1,0,-1,0)),(7,(1,-1,0,-1,-1,0)),(1,(1,-1,0,0,-1,-1)),(178,(1,-1,0,0,-1,0)),(1,(1,-1,0,0,-1,1)),(1,(1,-1,1,0,-1,0)),(29,(1,0,-1,0,-1,0)),(1,(1,0,-1,0,-1,1)),(36,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1))]
def typedRowShape32_44 : LPoly := [(7,(1,0,-1,1,0,0)),(-1,(1,0,-1,1,0,1)),(7,(1,0,0,-1,-1,-1)),(91,(1,0,0,-1,-1,0)),(36,(1,0,0,0,-1,-1)),(1270,(1,0,0,0,-1,0)),(36,(1,0,0,0,-1,1)),(29,(1,0,0,0,0,-1)),(1270,(1,0,0,0,0,0)),(29,(1,0,0,0,0,1)),(91,(1,0,0,1,0,0)),(7,(1,0,0,1,0,1)),(-1,(1,0,1,-1,-1,-1)),(7,(1,0,1,-1,-1,0)),(1,(1,0,1,0,-1,-1)),(29,(1,0,1,0,-1,0)),(1,(1,0,1,0,0,-1)),(36,(1,0,1,0,0,0)),(1,(1,1,-1,0,0,0)),(1,(1,1,0,0,0,-1))]
def typedRowShape32_45 : LPoly := [(178,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(7,(1,1,0,1,0,0)),(1,(1,1,1,0,0,0))]
def SixPartition32R8PRVal : LPoly := ((typedRowShape32_42++typedRowShape32_43)++(typedRowShape32_44++typedRowShape32_45))

def SixPartition32R8PRaw : LPoly := SixPartition32R8PLRaw++SixPartition32R8PRRaw
def typedRowShape32_46 : LPoly := [(3110,(0,0,0,0,0,1)),(2,(0,0,0,0,1,-1)),(286,(0,0,0,0,1,0)),(2,(0,0,0,0,1,1)),(1336,(0,0,0,1,0,0)),(216,(0,0,0,1,0,1)),(-44,(0,0,0,1,1,0)),(-2,(0,0,0,1,1,1)),(-2,(0,0,1,-1,-1,0)),(-66,(0,0,1,-1,0,-1)),(216,(0,0,1,-1,0,0)),(2,(0,0,1,0,-1,0)),(440,(0,0,1,0,0,-1)),(3110,(0,0,1,0,0,0)),(2,(0,0,1,0,1,0)),(70,(0,1,-1,0,0,0)),(2,(0,1,-1,0,0,1)),(2,(0,1,-1,1,0,0)),(2,(0,1,0,-1,0,-1)),(46,(0,1,0,-1,0,0))]
def typedRowShape32_47 : LPoly := [(70,(0,1,0,0,0,-1)),(2924,(0,1,0,0,0,0)),(70,(0,1,0,0,0,1)),(-82,(0,1,0,0,1,0)),(46,(0,1,0,1,0,0)),(2,(0,1,0,1,0,1)),(14,(0,1,0,1,1,0)),(2,(0,1,1,-1,0,0)),(2,(0,1,1,0,0,-1)),(70,(0,1,1,0,0,0)),(2,(1,-1,-1,0,-1,0)),(14,(1,-1,0,-1,-1,0)),(2,(1,-1,0,0,-1,-1)),(356,(1,-1,0,0,-1,0)),(2,(1,-1,0,0,-1,1)),(2,(1,-1,1,0,-1,0)),(58,(1,0,-1,0,-1,0)),(2,(1,0,-1,0,-1,1)),(72,(1,0,-1,0,0,0)),(2,(1,0,-1,0,0,1))]
def typedRowShape32_48 : LPoly := [(14,(1,0,-1,1,0,0)),(-2,(1,0,-1,1,0,1)),(14,(1,0,0,-1,-1,-1)),(182,(1,0,0,-1,-1,0)),(72,(1,0,0,0,-1,-1)),(2540,(1,0,0,0,-1,0)),(72,(1,0,0,0,-1,1)),(58,(1,0,0,0,0,-1)),(2540,(1,0,0,0,0,0)),(58,(1,0,0,0,0,1)),(182,(1,0,0,1,0,0)),(14,(1,0,0,1,0,1)),(-2,(1,0,1,-1,-1,-1)),(14,(1,0,1,-1,-1,0)),(2,(1,0,1,0,-1,-1)),(58,(1,0,1,0,-1,0)),(2,(1,0,1,0,0,-1)),(72,(1,0,1,0,0,0)),(2,(1,1,-1,0,0,0)),(2,(1,1,0,0,0,-1))]
def typedRowShape32_49 : LPoly := [(356,(1,1,0,0,0,0)),(2,(1,1,0,0,0,1)),(14,(1,1,0,1,0,0)),(2,(1,1,1,0,0,0))]
def SixPartition32R8PVal : LPoly := ((typedRowShape32_46++typedRowShape32_47)++(typedRowShape32_48++typedRowShape32_49))

def SixPartition32R8QLLRaw : LPoly := [(132,(0,0,0,-1,0,0)),(132,(0,0,1,0,0,-1)),(-66,(0,0,1,-1,0,-1)),(4,(1,0,0,0,-1,-1)),(4,(0,0,1,-1,0,0)),(-2,(1,0,1,-1,-1,-1)),(88,(1,0,0,-1,-1,0)),(88,(-1,0,0,0,0,0)),(-44,(0,0,0,-1,-1,0)),(4,(1,0,0,0,-1,-1)),(4,(-1,0,0,-1,0,0)),(-2,(0,0,0,-1,-1,-1)),(4,(0,0,0,-1,0,-1)),(4,(-1,0,1,0,0,0)),(-2,(-1,0,1,-1,0,-1)),(4,(1,0,0,-1,-1,0)),(4,(-1,0,1,0,0,0)),(-2,(0,0,1,-1,-1,0)),(164,(1,0,0,0,-1,0))]
def SixPartition32R8QLLVal : LPoly := [(132,(0,0,0,1,0,0)),(4,(0,0,0,1,0,1)),(-44,(0,0,0,1,1,0)),(-2,(0,0,0,1,1,1)),(-2,(0,0,1,-1,-1,0)),(-66,(0,0,1,-1,0,-1)),(4,(0,0,1,-1,0,0)),(132,(0,0,1,0,0,-1)),(8,(1,0,-1,0,0,0)),(-2,(1,0,-1,1,0,1)),(92,(1,0,0,-1,-1,0)),(8,(1,0,0,0,-1,-1)),(164,(1,0,0,0,-1,0)),(88,(1,0,0,0,0,0)),(4,(1,0,0,1,0,0)),(-2,(1,0,1,-1,-1,-1))]

def SixPartition32R8QLRRaw : LPoly := [(164,(-1,-1,0,0,0,0)),(-82,(0,-1,0,0,-1,0)),(3110,(0,0,0,0,0,-1)),(72,(1,0,0,0,-1,1)),(2376,(1,0,0,0,-1,0)),(64,(1,0,0,0,-1,-1)),(1204,(0,0,0,-1,0,0)),(212,(0,0,0,-1,0,-1)),(90,(1,0,0,-1,-1,0)),(14,(1,0,0,-1,-1,-1)),(58,(-1,0,1,0,1,0)),(2,(-1,0,1,0,1,-1)),(3110,(0,0,1,0,0,0)),(308,(0,0,1,0,0,-1)),(58,(1,0,1,0,-1,0)),(2,(1,0,1,0,-1,-1)),(212,(0,0,1,-1,0,0)),(14,(1,0,1,-1,-1,0)),(2,(0,-1,-1,1,0,0)),(2,(0,-1,-1,0,0,1))]
def SixPartition32R8QLRVal : LPoly := [(3110,(0,0,0,0,0,1)),(1204,(0,0,0,1,0,0)),(212,(0,0,0,1,0,1)),(212,(0,0,1,-1,0,0)),(308,(0,0,1,0,0,-1)),(3110,(0,0,1,0,0,0)),(-82,(0,1,0,0,1,0)),(2,(0,1,1,-1,0,0)),(2,(0,1,1,0,0,-1)),(58,(1,0,-1,0,-1,0)),(2,(1,0,-1,0,-1,1)),(14,(1,0,0,-1,-1,-1)),(90,(1,0,0,-1,-1,0)),(64,(1,0,0,0,-1,-1)),(2376,(1,0,0,0,-1,0)),(72,(1,0,0,0,-1,1)),(14,(1,0,1,-1,-1,0)),(2,(1,0,1,0,-1,-1)),(58,(1,0,1,0,-1,0)),(164,(1,1,0,0,0,0))]

def SixPartition32R8QLRaw : LPoly := SixPartition32R8QLLRaw++SixPartition32R8QLRRaw
def typedRowShape32_50 : LPoly := [(3110,(0,0,0,0,0,1)),(1336,(0,0,0,1,0,0)),(216,(0,0,0,1,0,1)),(-44,(0,0,0,1,1,0)),(-2,(0,0,0,1,1,1)),(-2,(0,0,1,-1,-1,0)),(-66,(0,0,1,-1,0,-1)),(216,(0,0,1,-1,0,0)),(440,(0,0,1,0,0,-1)),(3110,(0,0,1,0,0,0)),(-82,(0,1,0,0,1,0)),(2,(0,1,1,-1,0,0)),(2,(0,1,1,0,0,-1)),(58,(1,0,-1,0,-1,0)),(2,(1,0,-1,0,-1,1)),(8,(1,0,-1,0,0,0)),(-2,(1,0,-1,1,0,1)),(14,(1,0,0,-1,-1,-1)),(182,(1,0,0,-1,-1,0)),(72,(1,0,0,0,-1,-1))]
def typedRowShape32_51 : LPoly := [(2540,(1,0,0,0,-1,0)),(72,(1,0,0,0,-1,1)),(88,(1,0,0,0,0,0)),(4,(1,0,0,1,0,0)),(-2,(1,0,1,-1,-1,-1)),(14,(1,0,1,-1,-1,0)),(2,(1,0,1,0,-1,-1)),(58,(1,0,1,0,-1,0)),(164,(1,1,0,0,0,0))]
def SixPartition32R8QLVal : LPoly := (typedRowShape32_50++typedRowShape32_51)

def SixPartition32R8QRLRaw : LPoly := [(70,(0,-1,-1,0,0,0)),(2,(1,-1,-1,0,-1,0)),(2,(0,-1,0,1,0,1)),(46,(0,-1,0,1,0,0)),(70,(0,-1,0,0,0,1)),(2924,(0,-1,0,0,0,0)),(70,(0,-1,0,0,0,-1)),(2,(1,-1,0,0,-1,1)),(356,(1,-1,0,0,-1,0)),(2,(1,-1,0,0,-1,-1)),(46,(0,-1,0,-1,0,0)),(2,(0,-1,0,-1,0,-1)),(14,(1,-1,0,-1,-1,0)),(70,(0,-1,1,0,0,0)),(2,(0,-1,1,0,0,-1)),(2,(1,-1,1,0,-1,0)),(2,(0,-1,1,-1,0,0)),(2,(-1,0,-1,0,0,1)),(72,(-1,0,-1,0,0,0))]
def SixPartition32R8QRLVal : LPoly := [(70,(0,1,-1,0,0,0)),(2,(0,1,-1,0,0,1)),(2,(0,1,-1,1,0,0)),(2,(0,1,0,-1,0,-1)),(46,(0,1,0,-1,0,0)),(70,(0,1,0,0,0,-1)),(2924,(0,1,0,0,0,0)),(70,(0,1,0,0,0,1)),(46,(0,1,0,1,0,0)),(2,(0,1,0,1,0,1)),(70,(0,1,1,0,0,0)),(2,(1,-1,-1,0,-1,0)),(14,(1,-1,0,-1,-1,0)),(2,(1,-1,0,0,-1,-1)),(356,(1,-1,0,0,-1,0)),(2,(1,-1,0,0,-1,1)),(2,(1,-1,1,0,-1,0)),(2,(1,0,1,0,0,-1)),(72,(1,0,1,0,0,0))]

def SixPartition32R8QRRRaw : LPoly := [(2,(0,0,-1,0,-1,0)),(58,(-1,0,0,0,0,1)),(2452,(-1,0,0,0,0,0)),(58,(-1,0,0,0,0,-1)),(2,(0,0,0,0,-1,1)),(286,(0,0,0,0,-1,0)),(2,(0,0,0,0,-1,-1)),(178,(-1,0,0,-1,0,0)),(14,(-1,0,0,-1,0,-1)),(64,(-1,0,1,0,0,0)),(2,(-1,0,1,0,0,-1)),(2,(0,0,1,0,-1,0)),(14,(-1,0,1,-1,0,0)),(2,(-1,-1,-1,0,0,0)),(2,(-1,-1,0,0,0,1)),(192,(-1,-1,0,0,0,0)),(2,(-1,-1,0,0,0,-1)),(14,(-1,-1,0,-1,0,0)),(14,(0,-1,0,-1,-1,0)),(2,(-1,-1,1,0,0,0))]
def SixPartition32R8QRRVal : LPoly := [(2,(0,0,0,0,1,-1)),(286,(0,0,0,0,1,0)),(2,(0,0,0,0,1,1)),(2,(0,0,1,0,-1,0)),(2,(0,0,1,0,1,0)),(14,(0,1,0,1,1,0)),(64,(1,0,-1,0,0,0)),(2,(1,0,-1,0,0,1)),(14,(1,0,-1,1,0,0)),(58,(1,0,0,0,0,-1)),(2452,(1,0,0,0,0,0)),(58,(1,0,0,0,0,1)),(178,(1,0,0,1,0,0)),(14,(1,0,0,1,0,1)),(2,(1,1,-1,0,0,0)),(2,(1,1,0,0,0,-1)),(192,(1,1,0,0,0,0)),(2,(1,1,0,0,0,1)),(14,(1,1,0,1,0,0)),(2,(1,1,1,0,0,0))]

def SixPartition32R8QRRaw : LPoly := SixPartition32R8QRLRaw++SixPartition32R8QRRRaw
def typedRowShape32_52 : LPoly := [(2,(0,0,0,0,1,-1)),(286,(0,0,0,0,1,0)),(2,(0,0,0,0,1,1)),(2,(0,0,1,0,-1,0)),(2,(0,0,1,0,1,0)),(70,(0,1,-1,0,0,0)),(2,(0,1,-1,0,0,1)),(2,(0,1,-1,1,0,0)),(2,(0,1,0,-1,0,-1)),(46,(0,1,0,-1,0,0)),(70,(0,1,0,0,0,-1)),(2924,(0,1,0,0,0,0)),(70,(0,1,0,0,0,1)),(46,(0,1,0,1,0,0)),(2,(0,1,0,1,0,1)),(14,(0,1,0,1,1,0)),(70,(0,1,1,0,0,0)),(2,(1,-1,-1,0,-1,0)),(14,(1,-1,0,-1,-1,0)),(2,(1,-1,0,0,-1,-1))]
def typedRowShape32_53 : LPoly := [(356,(1,-1,0,0,-1,0)),(2,(1,-1,0,0,-1,1)),(2,(1,-1,1,0,-1,0)),(64,(1,0,-1,0,0,0)),(2,(1,0,-1,0,0,1)),(14,(1,0,-1,1,0,0)),(58,(1,0,0,0,0,-1)),(2452,(1,0,0,0,0,0)),(58,(1,0,0,0,0,1)),(178,(1,0,0,1,0,0)),(14,(1,0,0,1,0,1)),(2,(1,0,1,0,0,-1)),(72,(1,0,1,0,0,0)),(2,(1,1,-1,0,0,0)),(2,(1,1,0,0,0,-1)),(192,(1,1,0,0,0,0)),(2,(1,1,0,0,0,1)),(14,(1,1,0,1,0,0)),(2,(1,1,1,0,0,0))]
def SixPartition32R8QRVal : LPoly := (typedRowShape32_52++typedRowShape32_53)

def SixPartition32R8QRaw : LPoly := SixPartition32R8QLRaw++SixPartition32R8QRRaw
def typedRowShape32_54 : LPoly := [(3110,(0,0,0,0,0,1)),(2,(0,0,0,0,1,-1)),(286,(0,0,0,0,1,0)),(2,(0,0,0,0,1,1)),(1336,(0,0,0,1,0,0)),(216,(0,0,0,1,0,1)),(-44,(0,0,0,1,1,0)),(-2,(0,0,0,1,1,1)),(-2,(0,0,1,-1,-1,0)),(-66,(0,0,1,-1,0,-1)),(216,(0,0,1,-1,0,0)),(2,(0,0,1,0,-1,0)),(440,(0,0,1,0,0,-1)),(3110,(0,0,1,0,0,0)),(2,(0,0,1,0,1,0)),(70,(0,1,-1,0,0,0)),(2,(0,1,-1,0,0,1)),(2,(0,1,-1,1,0,0)),(2,(0,1,0,-1,0,-1)),(46,(0,1,0,-1,0,0))]
def typedRowShape32_55 : LPoly := [(70,(0,1,0,0,0,-1)),(2924,(0,1,0,0,0,0)),(70,(0,1,0,0,0,1)),(-82,(0,1,0,0,1,0)),(46,(0,1,0,1,0,0)),(2,(0,1,0,1,0,1)),(14,(0,1,0,1,1,0)),(2,(0,1,1,-1,0,0)),(2,(0,1,1,0,0,-1)),(70,(0,1,1,0,0,0)),(2,(1,-1,-1,0,-1,0)),(14,(1,-1,0,-1,-1,0)),(2,(1,-1,0,0,-1,-1)),(356,(1,-1,0,0,-1,0)),(2,(1,-1,0,0,-1,1)),(2,(1,-1,1,0,-1,0)),(58,(1,0,-1,0,-1,0)),(2,(1,0,-1,0,-1,1)),(72,(1,0,-1,0,0,0)),(2,(1,0,-1,0,0,1))]
def typedRowShape32_56 : LPoly := [(14,(1,0,-1,1,0,0)),(-2,(1,0,-1,1,0,1)),(14,(1,0,0,-1,-1,-1)),(182,(1,0,0,-1,-1,0)),(72,(1,0,0,0,-1,-1)),(2540,(1,0,0,0,-1,0)),(72,(1,0,0,0,-1,1)),(58,(1,0,0,0,0,-1)),(2540,(1,0,0,0,0,0)),(58,(1,0,0,0,0,1)),(182,(1,0,0,1,0,0)),(14,(1,0,0,1,0,1)),(-2,(1,0,1,-1,-1,-1)),(14,(1,0,1,-1,-1,0)),(2,(1,0,1,0,-1,-1)),(58,(1,0,1,0,-1,0)),(2,(1,0,1,0,0,-1)),(72,(1,0,1,0,0,0)),(2,(1,1,-1,0,0,0)),(2,(1,1,0,0,0,-1))]
def typedRowShape32_57 : LPoly := [(356,(1,1,0,0,0,0)),(2,(1,1,0,0,0,1)),(14,(1,1,0,1,0,0)),(2,(1,1,1,0,0,0))]
def SixPartition32R8QVal : LPoly := ((typedRowShape32_54++typedRowShape32_55)++(typedRowShape32_56++typedRowShape32_57))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R8PLLEq : normGapFuel 127 SixPartition32R8PLLRaw = SixPartition32R8PLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R8PLREq : normGapFuel 127 SixPartition32R8PLRRaw = SixPartition32R8PLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R8PLEq : normGapFuel 128 SixPartition32R8PLRaw = SixPartition32R8PLVal := by
  change addLP (normGapFuel 127 SixPartition32R8PLLRaw) (normGapFuel 127 SixPartition32R8PLRRaw) = SixPartition32R8PLVal
  rw [SixPartition32R8PLLEq,SixPartition32R8PLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R8PRLEq : normGapFuel 127 SixPartition32R8PRLRaw = SixPartition32R8PRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R8PRRLEq : normGapFuel 126 SixPartition32R8PRRLRaw = SixPartition32R8PRRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R8PRRREq : normGapFuel 126 SixPartition32R8PRRRRaw = SixPartition32R8PRRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R8PRREq : normGapFuel 127 SixPartition32R8PRRRaw = SixPartition32R8PRRVal := by
  change addLP (normGapFuel 126 SixPartition32R8PRRLRaw) (normGapFuel 126 SixPartition32R8PRRRRaw) = SixPartition32R8PRRVal
  rw [SixPartition32R8PRRLEq,SixPartition32R8PRRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R8PREq : normGapFuel 128 SixPartition32R8PRRaw = SixPartition32R8PRVal := by
  change addLP (normGapFuel 127 SixPartition32R8PRLRaw) (normGapFuel 127 SixPartition32R8PRRRaw) = SixPartition32R8PRVal
  rw [SixPartition32R8PRLEq,SixPartition32R8PRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R8PEq : normGapFuel 129 SixPartition32R8PRaw = SixPartition32R8PVal := by
  change addLP (normGapFuel 128 SixPartition32R8PLRaw) (normGapFuel 128 SixPartition32R8PRRaw) = SixPartition32R8PVal
  rw [SixPartition32R8PLEq,SixPartition32R8PREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R8QLLEq : normGapFuel 76 SixPartition32R8QLLRaw = SixPartition32R8QLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R8QLREq : normGapFuel 76 SixPartition32R8QLRRaw = SixPartition32R8QLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R8QLEq : normGapFuel 77 SixPartition32R8QLRaw = SixPartition32R8QLVal := by
  change addLP (normGapFuel 76 SixPartition32R8QLLRaw) (normGapFuel 76 SixPartition32R8QLRRaw) = SixPartition32R8QLVal
  rw [SixPartition32R8QLLEq,SixPartition32R8QLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R8QRLEq : normGapFuel 76 SixPartition32R8QRLRaw = SixPartition32R8QRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R8QRREq : normGapFuel 76 SixPartition32R8QRRRaw = SixPartition32R8QRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R8QREq : normGapFuel 77 SixPartition32R8QRRaw = SixPartition32R8QRVal := by
  change addLP (normGapFuel 76 SixPartition32R8QRLRaw) (normGapFuel 76 SixPartition32R8QRRRaw) = SixPartition32R8QRVal
  rw [SixPartition32R8QRLEq,SixPartition32R8QRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R8QEq : normGapFuel 78 SixPartition32R8QRaw = SixPartition32R8QVal := by
  change addLP (normGapFuel 77 SixPartition32R8QLRaw) (normGapFuel 77 SixPartition32R8QRRaw) = SixPartition32R8QVal
  rw [SixPartition32R8QLEq,SixPartition32R8QREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap32CompRow8 : normGapLP SixGap32Row8=normGapLP (compLP SixGap32CertRow8.1 SixGap32CertRow8.2) := by
  change normGapFuel 129 SixPartition32R8PRaw=normGapFuel 78 SixPartition32R8QRaw
  rw [SixPartition32R8PEq,SixPartition32R8QEq]
  rfl

def typedRowShape32_58 : LPoly := [(6,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,-1,0,-1)),(16,(-1,-1,0,-1,0,0)),(5,(-1,-1,0,0,0,-1)),(206,(-1,-1,0,0,0,0)),(5,(-1,-1,0,0,0,1)),(1,(-1,-1,1,-1,0,0)),(6,(-1,-1,1,0,0,0)),(56,(-1,0,-1,0,0,0)),(6,(-1,0,-1,0,0,1)),(40,(-1,0,-1,0,1,0)),(6,(-1,0,-1,0,1,1)),(16,(-1,0,-1,1,1,0)),(-5,(-1,0,-1,1,1,1)),(16,(-1,0,0,-1,0,-1)),(86,(-1,0,0,-1,0,0)),(40,(-1,0,0,0,0,-1)),(795,(-1,0,0,0,0,0)),(40,(-1,0,0,0,0,1)),(56,(-1,0,0,0,1,-1))]
def typedRowShape32_59 : LPoly := [(795,(-1,0,0,0,1,0)),(56,(-1,0,0,0,1,1)),(86,(-1,0,0,1,1,0)),(16,(-1,0,0,1,1,1)),(-5,(-1,0,1,-1,0,-1)),(16,(-1,0,1,-1,0,0)),(6,(-1,0,1,0,0,-1)),(56,(-1,0,1,0,0,0)),(6,(-1,0,1,0,1,-1)),(40,(-1,0,1,0,1,0)),(5,(-1,1,-1,0,1,0)),(1,(-1,1,-1,1,1,0)),(6,(-1,1,0,0,1,-1)),(206,(-1,1,0,0,1,0)),(6,(-1,1,0,0,1,1)),(16,(-1,1,0,1,1,0)),(1,(-1,1,0,1,1,1)),(5,(-1,1,1,0,1,0)),(-1,(0,-1,-1,0,-1,0)),(52,(0,-1,-1,0,0,0))]
def typedRowShape32_60 : LPoly := [(6,(0,-1,-1,0,0,1)),(4,(0,-1,-1,1,0,0)),(-1,(0,-1,-1,1,0,1)),(1,(0,-1,0,-1,-1,-1)),(16,(0,-1,0,-1,-1,0)),(4,(0,-1,0,-1,0,-1)),(30,(0,-1,0,-1,0,0)),(-1,(0,-1,0,0,-1,-1)),(-61,(0,-1,0,0,-1,0)),(-1,(0,-1,0,0,-1,1)),(52,(0,-1,0,0,0,-1)),(926,(0,-1,0,0,0,0)),(52,(0,-1,0,0,0,1)),(30,(0,-1,0,1,0,0)),(4,(0,-1,0,1,0,1)),(1,(0,-1,1,-1,-1,0)),(-1,(0,-1,1,-1,0,-1)),(4,(0,-1,1,-1,0,0)),(-1,(0,-1,1,0,-1,0)),(6,(0,-1,1,0,0,-1))]
def typedRowShape32_61 : LPoly := [(52,(0,-1,1,0,0,0)),(5,(0,0,-1,0,-1,0)),(995,(0,0,-1,0,0,0)),(273,(0,0,-1,0,0,1)),(5,(0,0,-1,0,1,0)),(103,(0,0,-1,1,0,0)),(-42,(0,0,-1,1,0,1)),(-4,(0,0,-1,1,1,0)),(1,(0,0,-1,1,1,1)),(-4,(0,0,0,-1,-1,-1)),(-24,(0,0,0,-1,-1,0)),(103,(0,0,0,-1,0,-1)),(370,(0,0,0,-1,0,0)),(5,(0,0,0,0,-1,-1)),(153,(0,0,0,0,-1,0)),(5,(0,0,0,0,-1,1)),(995,(0,0,0,0,0,-1)),(10856,(0,0,0,0,0,0)),(995,(0,0,0,0,0,1)),(5,(0,0,0,0,1,-1))]
def typedRowShape32_62 : LPoly := [(153,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(370,(0,0,0,1,0,0)),(103,(0,0,0,1,0,1)),(-24,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(1,(0,0,1,-1,-1,-1)),(-4,(0,0,1,-1,-1,0)),(-42,(0,0,1,-1,0,-1)),(103,(0,0,1,-1,0,0)),(5,(0,0,1,0,-1,0)),(273,(0,0,1,0,0,-1)),(995,(0,0,1,0,0,0)),(5,(0,0,1,0,1,0)),(52,(0,1,-1,0,0,0)),(6,(0,1,-1,0,0,1)),(-1,(0,1,-1,0,1,0)),(4,(0,1,-1,1,0,0)),(-1,(0,1,-1,1,0,1)),(1,(0,1,-1,1,1,0))]
def typedRowShape32_63 : LPoly := [(4,(0,1,0,-1,0,-1)),(30,(0,1,0,-1,0,0)),(52,(0,1,0,0,0,-1)),(926,(0,1,0,0,0,0)),(52,(0,1,0,0,0,1)),(-1,(0,1,0,0,1,-1)),(-61,(0,1,0,0,1,0)),(-1,(0,1,0,0,1,1)),(30,(0,1,0,1,0,0)),(4,(0,1,0,1,0,1)),(16,(0,1,0,1,1,0)),(1,(0,1,0,1,1,1)),(-1,(0,1,1,-1,0,-1)),(4,(0,1,1,-1,0,0)),(6,(0,1,1,0,0,-1)),(52,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0)),(5,(1,-1,-1,0,-1,0)),(1,(1,-1,0,-1,-1,-1)),(16,(1,-1,0,-1,-1,0))]
def typedRowShape32_64 : LPoly := [(6,(1,-1,0,0,-1,-1)),(206,(1,-1,0,0,-1,0)),(6,(1,-1,0,0,-1,1)),(1,(1,-1,1,-1,-1,0)),(5,(1,-1,1,0,-1,0)),(40,(1,0,-1,0,-1,0)),(6,(1,0,-1,0,-1,1)),(56,(1,0,-1,0,0,0)),(6,(1,0,-1,0,0,1)),(16,(1,0,-1,1,0,0)),(-5,(1,0,-1,1,0,1)),(16,(1,0,0,-1,-1,-1)),(86,(1,0,0,-1,-1,0)),(56,(1,0,0,0,-1,-1)),(795,(1,0,0,0,-1,0)),(56,(1,0,0,0,-1,1)),(40,(1,0,0,0,0,-1)),(795,(1,0,0,0,0,0)),(40,(1,0,0,0,0,1)),(86,(1,0,0,1,0,0))]
def typedRowShape32_65 : LPoly := [(16,(1,0,0,1,0,1)),(-5,(1,0,1,-1,-1,-1)),(16,(1,0,1,-1,-1,0)),(6,(1,0,1,0,-1,-1)),(40,(1,0,1,0,-1,0)),(6,(1,0,1,0,0,-1)),(56,(1,0,1,0,0,0)),(6,(1,1,-1,0,0,0)),(1,(1,1,-1,1,0,0)),(5,(1,1,0,0,0,-1)),(206,(1,1,0,0,0,0)),(5,(1,1,0,0,0,1)),(16,(1,1,0,1,0,0)),(1,(1,1,0,1,0,1)),(6,(1,1,1,0,0,0))]
def SixGap32Row9 : LPoly := (((typedRowShape32_58++typedRowShape32_59)++(typedRowShape32_60++typedRowShape32_61))++((typedRowShape32_62++typedRowShape32_63)++(typedRowShape32_64++typedRowShape32_65)))
def typedRowShape32_66 : Residual := [(1990,(0,0,0,0,0,-1)),(108,(1,0,0,0,-1,1)),(1346,(1,0,0,0,-1,0)),(108,(1,0,0,0,-1,-1)),(476,(0,0,0,-1,0,0)),(190,(0,0,0,-1,0,-1)),(152,(1,0,0,-1,-1,0)),(32,(1,0,0,-1,-1,-1)),(80,(-1,0,1,0,1,0)),(12,(-1,0,1,0,1,-1)),(1990,(0,0,1,0,0,0)),(330,(0,0,1,0,0,-1)),(80,(1,0,1,0,-1,0)),(12,(1,0,1,0,-1,-1)),(190,(0,0,1,-1,0,0)),(32,(1,0,1,-1,-1,0)),(8,(0,-1,-1,1,0,0)),(12,(0,-1,-1,0,0,1)),(104,(0,-1,-1,0,0,0)),(10,(1,-1,-1,0,-1,0))]
def typedRowShape32_67 : Residual := [(8,(0,-1,0,1,0,1)),(56,(0,-1,0,1,0,0)),(104,(0,-1,0,0,0,1)),(1852,(0,-1,0,0,0,0)),(104,(0,-1,0,0,0,-1)),(12,(1,-1,0,0,-1,1)),(404,(1,-1,0,0,-1,0)),(12,(1,-1,0,0,-1,-1)),(56,(0,-1,0,-1,0,0)),(8,(0,-1,0,-1,0,-1)),(32,(1,-1,0,-1,-1,0)),(2,(1,-1,0,-1,-1,-1)),(104,(0,-1,1,0,0,0)),(12,(0,-1,1,0,0,-1)),(10,(1,-1,1,0,-1,0)),(8,(0,-1,1,-1,0,0)),(2,(1,-1,1,-1,-1,0)),(12,(-1,0,-1,0,0,1)),(108,(-1,0,-1,0,0,0)),(10,(0,0,-1,0,-1,0))]
def typedRowShape32_68 : Residual := [(80,(-1,0,0,0,0,1)),(1590,(-1,0,0,0,0,0)),(80,(-1,0,0,0,0,-1)),(10,(0,0,0,0,-1,1)),(178,(0,0,0,0,-1,0)),(10,(0,0,0,0,-1,-1)),(152,(-1,0,0,-1,0,0)),(32,(-1,0,0,-1,0,-1)),(108,(-1,0,1,0,0,0)),(12,(-1,0,1,0,0,-1)),(10,(0,0,1,0,-1,0)),(32,(-1,0,1,-1,0,0)),(2,(0,0,1,-1,-1,-1)),(12,(-1,-1,-1,0,0,0)),(10,(-1,-1,0,0,0,1)),(160,(-1,-1,0,0,0,0)),(10,(-1,-1,0,0,0,-1)),(32,(-1,-1,0,-1,0,0)),(2,(-1,-1,0,-1,0,-1)),(32,(0,-1,0,-1,-1,0))]
def typedRowShape32_69 : Residual := [(2,(0,-1,0,-1,-1,-1)),(12,(-1,-1,1,0,0,0)),(2,(-1,-1,1,-1,0,0)),(2,(0,-1,1,-1,-1,0))]
def SixGap32CertRow9 : CertRow := ([(84,(0,0,0,-1,0,0),(0,0,1,0,0,-1)),(10,(1,0,0,-1,-1,0),(0,0,1,0,0,-1)),(2,(0,0,-1,0,0,1),(0,-1,0,1,0,0)),(2,(0,0,1,0,0,-1),(0,-1,0,-1,0,0)),(48,(0,0,0,-1,0,0),(0,0,0,0,-1,0)),(8,(0,0,0,-1,0,-1),(0,0,0,0,-1,0)),(10,(0,0,1,0,0,-1),(-1,0,0,-1,0,0)),(8,(0,0,1,-1,0,0),(0,0,0,0,-1,0)),(2,(1,-1,0,0,-1,0),(-1,0,-1,0,0,0)),(2,(1,0,0,0,-1,1),(-1,-1,0,0,0,0)),(122,(1,0,0,0,-1,0),(-1,-1,0,0,0,0)),(2,(1,0,0,0,-1,-1),(-1,-1,0,0,0,0)),(2,(1,-1,0,0,-1,0),(-1,0,1,0,0,0))],((typedRowShape32_66++typedRowShape32_67)++(typedRowShape32_68++typedRowShape32_69)))
def SixPartition32R9PLLLRaw : LPoly := [(6,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,-1,0,-1)),(16,(-1,-1,0,-1,0,0)),(5,(-1,-1,0,0,0,-1)),(206,(-1,-1,0,0,0,0)),(5,(-1,-1,0,0,0,1)),(1,(-1,-1,1,-1,0,0)),(6,(-1,-1,1,0,0,0)),(56,(-1,0,-1,0,0,0)),(6,(-1,0,-1,0,0,1)),(40,(-1,0,-1,0,1,0)),(6,(-1,0,-1,0,1,1)),(16,(-1,0,-1,1,1,0)),(-5,(-1,0,-1,1,1,1)),(16,(-1,0,0,-1,0,-1)),(86,(-1,0,0,-1,0,0)),(40,(-1,0,0,0,0,-1)),(795,(-1,0,0,0,0,0)),(40,(-1,0,0,0,0,1))]
def SixPartition32R9PLLLVal : LPoly := [(40,(1,0,0,0,0,-1)),(795,(1,0,0,0,0,0)),(40,(1,0,0,0,0,1)),(86,(1,0,0,1,0,0)),(16,(1,0,0,1,0,1)),(-5,(1,0,1,-1,-1,-1)),(16,(1,0,1,-1,-1,0)),(6,(1,0,1,0,-1,-1)),(40,(1,0,1,0,-1,0)),(6,(1,0,1,0,0,-1)),(56,(1,0,1,0,0,0)),(6,(1,1,-1,0,0,0)),(1,(1,1,-1,1,0,0)),(5,(1,1,0,0,0,-1)),(206,(1,1,0,0,0,0)),(5,(1,1,0,0,0,1)),(16,(1,1,0,1,0,0)),(1,(1,1,0,1,0,1)),(6,(1,1,1,0,0,0))]

def SixPartition32R9PLLRRaw : LPoly := [(56,(-1,0,0,0,1,-1)),(795,(-1,0,0,0,1,0)),(56,(-1,0,0,0,1,1)),(86,(-1,0,0,1,1,0)),(16,(-1,0,0,1,1,1)),(-5,(-1,0,1,-1,0,-1)),(16,(-1,0,1,-1,0,0)),(6,(-1,0,1,0,0,-1)),(56,(-1,0,1,0,0,0)),(6,(-1,0,1,0,1,-1)),(40,(-1,0,1,0,1,0)),(5,(-1,1,-1,0,1,0)),(1,(-1,1,-1,1,1,0)),(6,(-1,1,0,0,1,-1)),(206,(-1,1,0,0,1,0)),(6,(-1,1,0,0,1,1)),(16,(-1,1,0,1,1,0)),(1,(-1,1,0,1,1,1)),(5,(-1,1,1,0,1,0))]
def SixPartition32R9PLLRVal : LPoly := [(5,(1,-1,-1,0,-1,0)),(1,(1,-1,0,-1,-1,-1)),(16,(1,-1,0,-1,-1,0)),(6,(1,-1,0,0,-1,-1)),(206,(1,-1,0,0,-1,0)),(6,(1,-1,0,0,-1,1)),(1,(1,-1,1,-1,-1,0)),(5,(1,-1,1,0,-1,0)),(40,(1,0,-1,0,-1,0)),(6,(1,0,-1,0,-1,1)),(56,(1,0,-1,0,0,0)),(6,(1,0,-1,0,0,1)),(16,(1,0,-1,1,0,0)),(-5,(1,0,-1,1,0,1)),(16,(1,0,0,-1,-1,-1)),(86,(1,0,0,-1,-1,0)),(56,(1,0,0,0,-1,-1)),(795,(1,0,0,0,-1,0)),(56,(1,0,0,0,-1,1))]

def SixPartition32R9PLLRaw : LPoly := SixPartition32R9PLLLRaw++SixPartition32R9PLLRRaw
def typedRowShape32_70 : LPoly := [(5,(1,-1,-1,0,-1,0)),(1,(1,-1,0,-1,-1,-1)),(16,(1,-1,0,-1,-1,0)),(6,(1,-1,0,0,-1,-1)),(206,(1,-1,0,0,-1,0)),(6,(1,-1,0,0,-1,1)),(1,(1,-1,1,-1,-1,0)),(5,(1,-1,1,0,-1,0)),(40,(1,0,-1,0,-1,0)),(6,(1,0,-1,0,-1,1)),(56,(1,0,-1,0,0,0)),(6,(1,0,-1,0,0,1)),(16,(1,0,-1,1,0,0)),(-5,(1,0,-1,1,0,1)),(16,(1,0,0,-1,-1,-1)),(86,(1,0,0,-1,-1,0)),(56,(1,0,0,0,-1,-1)),(795,(1,0,0,0,-1,0)),(56,(1,0,0,0,-1,1)),(40,(1,0,0,0,0,-1))]
def typedRowShape32_71 : LPoly := [(795,(1,0,0,0,0,0)),(40,(1,0,0,0,0,1)),(86,(1,0,0,1,0,0)),(16,(1,0,0,1,0,1)),(-5,(1,0,1,-1,-1,-1)),(16,(1,0,1,-1,-1,0)),(6,(1,0,1,0,-1,-1)),(40,(1,0,1,0,-1,0)),(6,(1,0,1,0,0,-1)),(56,(1,0,1,0,0,0)),(6,(1,1,-1,0,0,0)),(1,(1,1,-1,1,0,0)),(5,(1,1,0,0,0,-1)),(206,(1,1,0,0,0,0)),(5,(1,1,0,0,0,1)),(16,(1,1,0,1,0,0)),(1,(1,1,0,1,0,1)),(6,(1,1,1,0,0,0))]
def SixPartition32R9PLLVal : LPoly := (typedRowShape32_70++typedRowShape32_71)

def SixPartition32R9PLRLRaw : LPoly := [(-1,(0,-1,-1,0,-1,0)),(52,(0,-1,-1,0,0,0)),(6,(0,-1,-1,0,0,1)),(4,(0,-1,-1,1,0,0)),(-1,(0,-1,-1,1,0,1)),(1,(0,-1,0,-1,-1,-1)),(16,(0,-1,0,-1,-1,0)),(4,(0,-1,0,-1,0,-1)),(30,(0,-1,0,-1,0,0)),(-1,(0,-1,0,0,-1,-1)),(-61,(0,-1,0,0,-1,0)),(-1,(0,-1,0,0,-1,1)),(52,(0,-1,0,0,0,-1)),(926,(0,-1,0,0,0,0)),(52,(0,-1,0,0,0,1)),(30,(0,-1,0,1,0,0)),(4,(0,-1,0,1,0,1)),(1,(0,-1,1,-1,-1,0)),(-1,(0,-1,1,-1,0,-1))]
def SixPartition32R9PLRLVal : LPoly := [(-1,(0,1,-1,1,0,1)),(1,(0,1,-1,1,1,0)),(4,(0,1,0,-1,0,-1)),(30,(0,1,0,-1,0,0)),(52,(0,1,0,0,0,-1)),(926,(0,1,0,0,0,0)),(52,(0,1,0,0,0,1)),(-1,(0,1,0,0,1,-1)),(-61,(0,1,0,0,1,0)),(-1,(0,1,0,0,1,1)),(30,(0,1,0,1,0,0)),(4,(0,1,0,1,0,1)),(16,(0,1,0,1,1,0)),(1,(0,1,0,1,1,1)),(-1,(0,1,1,-1,0,-1)),(4,(0,1,1,-1,0,0)),(6,(0,1,1,0,0,-1)),(52,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0))]

def SixPartition32R9PLRRRaw : LPoly := [(4,(0,-1,1,-1,0,0)),(-1,(0,-1,1,0,-1,0)),(6,(0,-1,1,0,0,-1)),(52,(0,-1,1,0,0,0)),(5,(0,0,-1,0,-1,0)),(995,(0,0,-1,0,0,0)),(273,(0,0,-1,0,0,1)),(5,(0,0,-1,0,1,0)),(103,(0,0,-1,1,0,0)),(-42,(0,0,-1,1,0,1)),(-4,(0,0,-1,1,1,0)),(1,(0,0,-1,1,1,1)),(-4,(0,0,0,-1,-1,-1)),(-24,(0,0,0,-1,-1,0)),(103,(0,0,0,-1,0,-1)),(370,(0,0,0,-1,0,0)),(5,(0,0,0,0,-1,-1)),(153,(0,0,0,0,-1,0)),(5,(0,0,0,0,-1,1)),(995,(0,0,0,0,0,-1))]
def SixPartition32R9PLRRVal : LPoly := [(995,(0,0,0,0,0,1)),(5,(0,0,0,0,1,-1)),(153,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(370,(0,0,0,1,0,0)),(103,(0,0,0,1,0,1)),(-24,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(1,(0,0,1,-1,-1,-1)),(-4,(0,0,1,-1,-1,0)),(-42,(0,0,1,-1,0,-1)),(103,(0,0,1,-1,0,0)),(5,(0,0,1,0,-1,0)),(273,(0,0,1,0,0,-1)),(995,(0,0,1,0,0,0)),(5,(0,0,1,0,1,0)),(52,(0,1,-1,0,0,0)),(6,(0,1,-1,0,0,1)),(-1,(0,1,-1,0,1,0)),(4,(0,1,-1,1,0,0))]

def SixPartition32R9PLRRaw : LPoly := SixPartition32R9PLRLRaw++SixPartition32R9PLRRRaw
def typedRowShape32_72 : LPoly := [(995,(0,0,0,0,0,1)),(5,(0,0,0,0,1,-1)),(153,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(370,(0,0,0,1,0,0)),(103,(0,0,0,1,0,1)),(-24,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(1,(0,0,1,-1,-1,-1)),(-4,(0,0,1,-1,-1,0)),(-42,(0,0,1,-1,0,-1)),(103,(0,0,1,-1,0,0)),(5,(0,0,1,0,-1,0)),(273,(0,0,1,0,0,-1)),(995,(0,0,1,0,0,0)),(5,(0,0,1,0,1,0)),(52,(0,1,-1,0,0,0)),(6,(0,1,-1,0,0,1)),(-1,(0,1,-1,0,1,0)),(4,(0,1,-1,1,0,0))]
def typedRowShape32_73 : LPoly := [(-1,(0,1,-1,1,0,1)),(1,(0,1,-1,1,1,0)),(4,(0,1,0,-1,0,-1)),(30,(0,1,0,-1,0,0)),(52,(0,1,0,0,0,-1)),(926,(0,1,0,0,0,0)),(52,(0,1,0,0,0,1)),(-1,(0,1,0,0,1,-1)),(-61,(0,1,0,0,1,0)),(-1,(0,1,0,0,1,1)),(30,(0,1,0,1,0,0)),(4,(0,1,0,1,0,1)),(16,(0,1,0,1,1,0)),(1,(0,1,0,1,1,1)),(-1,(0,1,1,-1,0,-1)),(4,(0,1,1,-1,0,0)),(6,(0,1,1,0,0,-1)),(52,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0))]
def SixPartition32R9PLRVal : LPoly := (typedRowShape32_72++typedRowShape32_73)

def SixPartition32R9PLRaw : LPoly := SixPartition32R9PLLRaw++SixPartition32R9PLRRaw
def typedRowShape32_74 : LPoly := [(995,(0,0,0,0,0,1)),(5,(0,0,0,0,1,-1)),(153,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(370,(0,0,0,1,0,0)),(103,(0,0,0,1,0,1)),(-24,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(1,(0,0,1,-1,-1,-1)),(-4,(0,0,1,-1,-1,0)),(-42,(0,0,1,-1,0,-1)),(103,(0,0,1,-1,0,0)),(5,(0,0,1,0,-1,0)),(273,(0,0,1,0,0,-1)),(995,(0,0,1,0,0,0)),(5,(0,0,1,0,1,0)),(52,(0,1,-1,0,0,0)),(6,(0,1,-1,0,0,1)),(-1,(0,1,-1,0,1,0)),(4,(0,1,-1,1,0,0))]
def typedRowShape32_75 : LPoly := [(-1,(0,1,-1,1,0,1)),(1,(0,1,-1,1,1,0)),(4,(0,1,0,-1,0,-1)),(30,(0,1,0,-1,0,0)),(52,(0,1,0,0,0,-1)),(926,(0,1,0,0,0,0)),(52,(0,1,0,0,0,1)),(-1,(0,1,0,0,1,-1)),(-61,(0,1,0,0,1,0)),(-1,(0,1,0,0,1,1)),(30,(0,1,0,1,0,0)),(4,(0,1,0,1,0,1)),(16,(0,1,0,1,1,0)),(1,(0,1,0,1,1,1)),(-1,(0,1,1,-1,0,-1)),(4,(0,1,1,-1,0,0)),(6,(0,1,1,0,0,-1)),(52,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0)),(5,(1,-1,-1,0,-1,0))]
def typedRowShape32_76 : LPoly := [(1,(1,-1,0,-1,-1,-1)),(16,(1,-1,0,-1,-1,0)),(6,(1,-1,0,0,-1,-1)),(206,(1,-1,0,0,-1,0)),(6,(1,-1,0,0,-1,1)),(1,(1,-1,1,-1,-1,0)),(5,(1,-1,1,0,-1,0)),(40,(1,0,-1,0,-1,0)),(6,(1,0,-1,0,-1,1)),(56,(1,0,-1,0,0,0)),(6,(1,0,-1,0,0,1)),(16,(1,0,-1,1,0,0)),(-5,(1,0,-1,1,0,1)),(16,(1,0,0,-1,-1,-1)),(86,(1,0,0,-1,-1,0)),(56,(1,0,0,0,-1,-1)),(795,(1,0,0,0,-1,0)),(56,(1,0,0,0,-1,1)),(40,(1,0,0,0,0,-1)),(795,(1,0,0,0,0,0))]
def typedRowShape32_77 : LPoly := [(40,(1,0,0,0,0,1)),(86,(1,0,0,1,0,0)),(16,(1,0,0,1,0,1)),(-5,(1,0,1,-1,-1,-1)),(16,(1,0,1,-1,-1,0)),(6,(1,0,1,0,-1,-1)),(40,(1,0,1,0,-1,0)),(6,(1,0,1,0,0,-1)),(56,(1,0,1,0,0,0)),(6,(1,1,-1,0,0,0)),(1,(1,1,-1,1,0,0)),(5,(1,1,0,0,0,-1)),(206,(1,1,0,0,0,0)),(5,(1,1,0,0,0,1)),(16,(1,1,0,1,0,0)),(1,(1,1,0,1,0,1)),(6,(1,1,1,0,0,0))]
def SixPartition32R9PLVal : LPoly := ((typedRowShape32_74++typedRowShape32_75)++(typedRowShape32_76++typedRowShape32_77))

def SixPartition32R9PRLLRaw : LPoly := [(10856,(0,0,0,0,0,0)),(995,(0,0,0,0,0,1)),(5,(0,0,0,0,1,-1)),(153,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(370,(0,0,0,1,0,0)),(103,(0,0,0,1,0,1)),(-24,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(1,(0,0,1,-1,-1,-1)),(-4,(0,0,1,-1,-1,0)),(-42,(0,0,1,-1,0,-1)),(103,(0,0,1,-1,0,0)),(5,(0,0,1,0,-1,0)),(273,(0,0,1,0,0,-1)),(995,(0,0,1,0,0,0)),(5,(0,0,1,0,1,0)),(52,(0,1,-1,0,0,0)),(6,(0,1,-1,0,0,1))]
def SixPartition32R9PRLLVal : LPoly := [(995,(0,0,0,0,0,1)),(5,(0,0,0,0,1,-1)),(153,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(370,(0,0,0,1,0,0)),(103,(0,0,0,1,0,1)),(-24,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(1,(0,0,1,-1,-1,-1)),(-4,(0,0,1,-1,-1,0)),(-42,(0,0,1,-1,0,-1)),(103,(0,0,1,-1,0,0)),(5,(0,0,1,0,-1,0)),(273,(0,0,1,0,0,-1)),(995,(0,0,1,0,0,0)),(5,(0,0,1,0,1,0)),(52,(0,1,-1,0,0,0)),(6,(0,1,-1,0,0,1))]

def SixPartition32R9PRLRRaw : LPoly := [(-1,(0,1,-1,0,1,0)),(4,(0,1,-1,1,0,0)),(-1,(0,1,-1,1,0,1)),(1,(0,1,-1,1,1,0)),(4,(0,1,0,-1,0,-1)),(30,(0,1,0,-1,0,0)),(52,(0,1,0,0,0,-1)),(926,(0,1,0,0,0,0)),(52,(0,1,0,0,0,1)),(-1,(0,1,0,0,1,-1)),(-61,(0,1,0,0,1,0)),(-1,(0,1,0,0,1,1)),(30,(0,1,0,1,0,0)),(4,(0,1,0,1,0,1)),(16,(0,1,0,1,1,0)),(1,(0,1,0,1,1,1)),(-1,(0,1,1,-1,0,-1)),(4,(0,1,1,-1,0,0)),(6,(0,1,1,0,0,-1)),(52,(0,1,1,0,0,0))]
def SixPartition32R9PRLRVal : LPoly := [(-1,(0,1,-1,0,1,0)),(4,(0,1,-1,1,0,0)),(-1,(0,1,-1,1,0,1)),(1,(0,1,-1,1,1,0)),(4,(0,1,0,-1,0,-1)),(30,(0,1,0,-1,0,0)),(52,(0,1,0,0,0,-1)),(926,(0,1,0,0,0,0)),(52,(0,1,0,0,0,1)),(-1,(0,1,0,0,1,-1)),(-61,(0,1,0,0,1,0)),(-1,(0,1,0,0,1,1)),(30,(0,1,0,1,0,0)),(4,(0,1,0,1,0,1)),(16,(0,1,0,1,1,0)),(1,(0,1,0,1,1,1)),(-1,(0,1,1,-1,0,-1)),(4,(0,1,1,-1,0,0)),(6,(0,1,1,0,0,-1)),(52,(0,1,1,0,0,0))]

def SixPartition32R9PRLRaw : LPoly := SixPartition32R9PRLLRaw++SixPartition32R9PRLRRaw
def typedRowShape32_78 : LPoly := [(995,(0,0,0,0,0,1)),(5,(0,0,0,0,1,-1)),(153,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(370,(0,0,0,1,0,0)),(103,(0,0,0,1,0,1)),(-24,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(1,(0,0,1,-1,-1,-1)),(-4,(0,0,1,-1,-1,0)),(-42,(0,0,1,-1,0,-1)),(103,(0,0,1,-1,0,0)),(5,(0,0,1,0,-1,0)),(273,(0,0,1,0,0,-1)),(995,(0,0,1,0,0,0)),(5,(0,0,1,0,1,0)),(52,(0,1,-1,0,0,0)),(6,(0,1,-1,0,0,1)),(-1,(0,1,-1,0,1,0)),(4,(0,1,-1,1,0,0))]
def typedRowShape32_79 : LPoly := [(-1,(0,1,-1,1,0,1)),(1,(0,1,-1,1,1,0)),(4,(0,1,0,-1,0,-1)),(30,(0,1,0,-1,0,0)),(52,(0,1,0,0,0,-1)),(926,(0,1,0,0,0,0)),(52,(0,1,0,0,0,1)),(-1,(0,1,0,0,1,-1)),(-61,(0,1,0,0,1,0)),(-1,(0,1,0,0,1,1)),(30,(0,1,0,1,0,0)),(4,(0,1,0,1,0,1)),(16,(0,1,0,1,1,0)),(1,(0,1,0,1,1,1)),(-1,(0,1,1,-1,0,-1)),(4,(0,1,1,-1,0,0)),(6,(0,1,1,0,0,-1)),(52,(0,1,1,0,0,0))]
def SixPartition32R9PRLVal : LPoly := (typedRowShape32_78++typedRowShape32_79)

def SixPartition32R9PRRLRaw : LPoly := [(-1,(0,1,1,0,1,0)),(5,(1,-1,-1,0,-1,0)),(1,(1,-1,0,-1,-1,-1)),(16,(1,-1,0,-1,-1,0)),(6,(1,-1,0,0,-1,-1)),(206,(1,-1,0,0,-1,0)),(6,(1,-1,0,0,-1,1)),(1,(1,-1,1,-1,-1,0)),(5,(1,-1,1,0,-1,0)),(40,(1,0,-1,0,-1,0)),(6,(1,0,-1,0,-1,1)),(56,(1,0,-1,0,0,0)),(6,(1,0,-1,0,0,1)),(16,(1,0,-1,1,0,0)),(-5,(1,0,-1,1,0,1)),(16,(1,0,0,-1,-1,-1)),(86,(1,0,0,-1,-1,0)),(56,(1,0,0,0,-1,-1)),(795,(1,0,0,0,-1,0))]
def SixPartition32R9PRRLVal : LPoly := [(-1,(0,1,1,0,1,0)),(5,(1,-1,-1,0,-1,0)),(1,(1,-1,0,-1,-1,-1)),(16,(1,-1,0,-1,-1,0)),(6,(1,-1,0,0,-1,-1)),(206,(1,-1,0,0,-1,0)),(6,(1,-1,0,0,-1,1)),(1,(1,-1,1,-1,-1,0)),(5,(1,-1,1,0,-1,0)),(40,(1,0,-1,0,-1,0)),(6,(1,0,-1,0,-1,1)),(56,(1,0,-1,0,0,0)),(6,(1,0,-1,0,0,1)),(16,(1,0,-1,1,0,0)),(-5,(1,0,-1,1,0,1)),(16,(1,0,0,-1,-1,-1)),(86,(1,0,0,-1,-1,0)),(56,(1,0,0,0,-1,-1)),(795,(1,0,0,0,-1,0))]

def SixPartition32R9PRRRRaw : LPoly := [(56,(1,0,0,0,-1,1)),(40,(1,0,0,0,0,-1)),(795,(1,0,0,0,0,0)),(40,(1,0,0,0,0,1)),(86,(1,0,0,1,0,0)),(16,(1,0,0,1,0,1)),(-5,(1,0,1,-1,-1,-1)),(16,(1,0,1,-1,-1,0)),(6,(1,0,1,0,-1,-1)),(40,(1,0,1,0,-1,0)),(6,(1,0,1,0,0,-1)),(56,(1,0,1,0,0,0)),(6,(1,1,-1,0,0,0)),(1,(1,1,-1,1,0,0)),(5,(1,1,0,0,0,-1)),(206,(1,1,0,0,0,0)),(5,(1,1,0,0,0,1)),(16,(1,1,0,1,0,0)),(1,(1,1,0,1,0,1)),(6,(1,1,1,0,0,0))]
def SixPartition32R9PRRRVal : LPoly := [(56,(1,0,0,0,-1,1)),(40,(1,0,0,0,0,-1)),(795,(1,0,0,0,0,0)),(40,(1,0,0,0,0,1)),(86,(1,0,0,1,0,0)),(16,(1,0,0,1,0,1)),(-5,(1,0,1,-1,-1,-1)),(16,(1,0,1,-1,-1,0)),(6,(1,0,1,0,-1,-1)),(40,(1,0,1,0,-1,0)),(6,(1,0,1,0,0,-1)),(56,(1,0,1,0,0,0)),(6,(1,1,-1,0,0,0)),(1,(1,1,-1,1,0,0)),(5,(1,1,0,0,0,-1)),(206,(1,1,0,0,0,0)),(5,(1,1,0,0,0,1)),(16,(1,1,0,1,0,0)),(1,(1,1,0,1,0,1)),(6,(1,1,1,0,0,0))]

def SixPartition32R9PRRRaw : LPoly := SixPartition32R9PRRLRaw++SixPartition32R9PRRRRaw
def typedRowShape32_80 : LPoly := [(-1,(0,1,1,0,1,0)),(5,(1,-1,-1,0,-1,0)),(1,(1,-1,0,-1,-1,-1)),(16,(1,-1,0,-1,-1,0)),(6,(1,-1,0,0,-1,-1)),(206,(1,-1,0,0,-1,0)),(6,(1,-1,0,0,-1,1)),(1,(1,-1,1,-1,-1,0)),(5,(1,-1,1,0,-1,0)),(40,(1,0,-1,0,-1,0)),(6,(1,0,-1,0,-1,1)),(56,(1,0,-1,0,0,0)),(6,(1,0,-1,0,0,1)),(16,(1,0,-1,1,0,0)),(-5,(1,0,-1,1,0,1)),(16,(1,0,0,-1,-1,-1)),(86,(1,0,0,-1,-1,0)),(56,(1,0,0,0,-1,-1)),(795,(1,0,0,0,-1,0)),(56,(1,0,0,0,-1,1))]
def typedRowShape32_81 : LPoly := [(40,(1,0,0,0,0,-1)),(795,(1,0,0,0,0,0)),(40,(1,0,0,0,0,1)),(86,(1,0,0,1,0,0)),(16,(1,0,0,1,0,1)),(-5,(1,0,1,-1,-1,-1)),(16,(1,0,1,-1,-1,0)),(6,(1,0,1,0,-1,-1)),(40,(1,0,1,0,-1,0)),(6,(1,0,1,0,0,-1)),(56,(1,0,1,0,0,0)),(6,(1,1,-1,0,0,0)),(1,(1,1,-1,1,0,0)),(5,(1,1,0,0,0,-1)),(206,(1,1,0,0,0,0)),(5,(1,1,0,0,0,1)),(16,(1,1,0,1,0,0)),(1,(1,1,0,1,0,1)),(6,(1,1,1,0,0,0))]
def SixPartition32R9PRRVal : LPoly := (typedRowShape32_80++typedRowShape32_81)

def SixPartition32R9PRRaw : LPoly := SixPartition32R9PRLRaw++SixPartition32R9PRRRaw
def typedRowShape32_82 : LPoly := [(995,(0,0,0,0,0,1)),(5,(0,0,0,0,1,-1)),(153,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(370,(0,0,0,1,0,0)),(103,(0,0,0,1,0,1)),(-24,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(1,(0,0,1,-1,-1,-1)),(-4,(0,0,1,-1,-1,0)),(-42,(0,0,1,-1,0,-1)),(103,(0,0,1,-1,0,0)),(5,(0,0,1,0,-1,0)),(273,(0,0,1,0,0,-1)),(995,(0,0,1,0,0,0)),(5,(0,0,1,0,1,0)),(52,(0,1,-1,0,0,0)),(6,(0,1,-1,0,0,1)),(-1,(0,1,-1,0,1,0)),(4,(0,1,-1,1,0,0))]
def typedRowShape32_83 : LPoly := [(-1,(0,1,-1,1,0,1)),(1,(0,1,-1,1,1,0)),(4,(0,1,0,-1,0,-1)),(30,(0,1,0,-1,0,0)),(52,(0,1,0,0,0,-1)),(926,(0,1,0,0,0,0)),(52,(0,1,0,0,0,1)),(-1,(0,1,0,0,1,-1)),(-61,(0,1,0,0,1,0)),(-1,(0,1,0,0,1,1)),(30,(0,1,0,1,0,0)),(4,(0,1,0,1,0,1)),(16,(0,1,0,1,1,0)),(1,(0,1,0,1,1,1)),(-1,(0,1,1,-1,0,-1)),(4,(0,1,1,-1,0,0)),(6,(0,1,1,0,0,-1)),(52,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0)),(5,(1,-1,-1,0,-1,0))]
def typedRowShape32_84 : LPoly := [(1,(1,-1,0,-1,-1,-1)),(16,(1,-1,0,-1,-1,0)),(6,(1,-1,0,0,-1,-1)),(206,(1,-1,0,0,-1,0)),(6,(1,-1,0,0,-1,1)),(1,(1,-1,1,-1,-1,0)),(5,(1,-1,1,0,-1,0)),(40,(1,0,-1,0,-1,0)),(6,(1,0,-1,0,-1,1)),(56,(1,0,-1,0,0,0)),(6,(1,0,-1,0,0,1)),(16,(1,0,-1,1,0,0)),(-5,(1,0,-1,1,0,1)),(16,(1,0,0,-1,-1,-1)),(86,(1,0,0,-1,-1,0)),(56,(1,0,0,0,-1,-1)),(795,(1,0,0,0,-1,0)),(56,(1,0,0,0,-1,1)),(40,(1,0,0,0,0,-1)),(795,(1,0,0,0,0,0))]
def typedRowShape32_85 : LPoly := [(40,(1,0,0,0,0,1)),(86,(1,0,0,1,0,0)),(16,(1,0,0,1,0,1)),(-5,(1,0,1,-1,-1,-1)),(16,(1,0,1,-1,-1,0)),(6,(1,0,1,0,-1,-1)),(40,(1,0,1,0,-1,0)),(6,(1,0,1,0,0,-1)),(56,(1,0,1,0,0,0)),(6,(1,1,-1,0,0,0)),(1,(1,1,-1,1,0,0)),(5,(1,1,0,0,0,-1)),(206,(1,1,0,0,0,0)),(5,(1,1,0,0,0,1)),(16,(1,1,0,1,0,0)),(1,(1,1,0,1,0,1)),(6,(1,1,1,0,0,0))]
def SixPartition32R9PRVal : LPoly := ((typedRowShape32_82++typedRowShape32_83)++(typedRowShape32_84++typedRowShape32_85))

def SixPartition32R9PRaw : LPoly := SixPartition32R9PLRaw++SixPartition32R9PRRaw
def typedRowShape32_86 : LPoly := [(1990,(0,0,0,0,0,1)),(10,(0,0,0,0,1,-1)),(306,(0,0,0,0,1,0)),(10,(0,0,0,0,1,1)),(740,(0,0,0,1,0,0)),(206,(0,0,0,1,0,1)),(-48,(0,0,0,1,1,0)),(-8,(0,0,0,1,1,1)),(2,(0,0,1,-1,-1,-1)),(-8,(0,0,1,-1,-1,0)),(-84,(0,0,1,-1,0,-1)),(206,(0,0,1,-1,0,0)),(10,(0,0,1,0,-1,0)),(546,(0,0,1,0,0,-1)),(1990,(0,0,1,0,0,0)),(10,(0,0,1,0,1,0)),(104,(0,1,-1,0,0,0)),(12,(0,1,-1,0,0,1)),(-2,(0,1,-1,0,1,0)),(8,(0,1,-1,1,0,0))]
def typedRowShape32_87 : LPoly := [(-2,(0,1,-1,1,0,1)),(2,(0,1,-1,1,1,0)),(8,(0,1,0,-1,0,-1)),(60,(0,1,0,-1,0,0)),(104,(0,1,0,0,0,-1)),(1852,(0,1,0,0,0,0)),(104,(0,1,0,0,0,1)),(-2,(0,1,0,0,1,-1)),(-122,(0,1,0,0,1,0)),(-2,(0,1,0,0,1,1)),(60,(0,1,0,1,0,0)),(8,(0,1,0,1,0,1)),(32,(0,1,0,1,1,0)),(2,(0,1,0,1,1,1)),(-2,(0,1,1,-1,0,-1)),(8,(0,1,1,-1,0,0)),(12,(0,1,1,0,0,-1)),(104,(0,1,1,0,0,0)),(-2,(0,1,1,0,1,0)),(10,(1,-1,-1,0,-1,0))]
def typedRowShape32_88 : LPoly := [(2,(1,-1,0,-1,-1,-1)),(32,(1,-1,0,-1,-1,0)),(12,(1,-1,0,0,-1,-1)),(412,(1,-1,0,0,-1,0)),(12,(1,-1,0,0,-1,1)),(2,(1,-1,1,-1,-1,0)),(10,(1,-1,1,0,-1,0)),(80,(1,0,-1,0,-1,0)),(12,(1,0,-1,0,-1,1)),(112,(1,0,-1,0,0,0)),(12,(1,0,-1,0,0,1)),(32,(1,0,-1,1,0,0)),(-10,(1,0,-1,1,0,1)),(32,(1,0,0,-1,-1,-1)),(172,(1,0,0,-1,-1,0)),(112,(1,0,0,0,-1,-1)),(1590,(1,0,0,0,-1,0)),(112,(1,0,0,0,-1,1)),(80,(1,0,0,0,0,-1)),(1590,(1,0,0,0,0,0))]
def typedRowShape32_89 : LPoly := [(80,(1,0,0,0,0,1)),(172,(1,0,0,1,0,0)),(32,(1,0,0,1,0,1)),(-10,(1,0,1,-1,-1,-1)),(32,(1,0,1,-1,-1,0)),(12,(1,0,1,0,-1,-1)),(80,(1,0,1,0,-1,0)),(12,(1,0,1,0,0,-1)),(112,(1,0,1,0,0,0)),(12,(1,1,-1,0,0,0)),(2,(1,1,-1,1,0,0)),(10,(1,1,0,0,0,-1)),(412,(1,1,0,0,0,0)),(10,(1,1,0,0,0,1)),(32,(1,1,0,1,0,0)),(2,(1,1,0,1,0,1)),(12,(1,1,1,0,0,0))]
def SixPartition32R9PVal : LPoly := ((typedRowShape32_86++typedRowShape32_87)++(typedRowShape32_88++typedRowShape32_89))

def typedRowShape32_90 : LPoly := [(168,(0,0,0,-1,0,0)),(168,(0,0,1,0,0,-1)),(-84,(0,0,1,-1,0,-1)),(20,(1,0,0,-1,-1,0)),(20,(0,0,1,0,0,-1)),(-10,(1,0,1,-1,-1,-1)),(4,(0,0,-1,0,0,1)),(4,(0,-1,0,1,0,0)),(-2,(0,-1,-1,1,0,1)),(4,(0,0,1,0,0,-1)),(4,(0,-1,0,-1,0,0)),(-2,(0,-1,1,-1,0,-1)),(96,(0,0,0,-1,0,0)),(96,(0,0,0,0,-1,0)),(-48,(0,0,0,-1,-1,0)),(16,(0,0,0,-1,0,-1)),(16,(0,0,0,0,-1,0)),(-8,(0,0,0,-1,-1,-1)),(20,(0,0,1,0,0,-1)),(20,(-1,0,0,-1,0,0))]
def typedRowShape32_91 : LPoly := [(-10,(-1,0,1,-1,0,-1)),(16,(0,0,1,-1,0,0)),(16,(0,0,0,0,-1,0)),(-8,(0,0,1,-1,-1,0)),(4,(1,-1,0,0,-1,0))]
def SixPartition32R9QLLRaw : LPoly := (typedRowShape32_90++typedRowShape32_91)
def SixPartition32R9QLLVal : LPoly := [(128,(0,0,0,0,1,0)),(264,(0,0,0,1,0,0)),(16,(0,0,0,1,0,1)),(-48,(0,0,0,1,1,0)),(-8,(0,0,0,1,1,1)),(-8,(0,0,1,-1,-1,0)),(-84,(0,0,1,-1,0,-1)),(16,(0,0,1,-1,0,0)),(216,(0,0,1,0,0,-1)),(-2,(0,1,-1,1,0,1)),(4,(0,1,0,-1,0,0)),(4,(0,1,0,1,0,0)),(-2,(0,1,1,-1,0,-1)),(4,(1,-1,0,0,-1,0)),(-10,(1,0,-1,1,0,1)),(20,(1,0,0,-1,-1,0)),(20,(1,0,0,1,0,0)),(-10,(1,0,1,-1,-1,-1))]

def typedRowShape32_92 : LPoly := [(4,(-1,0,-1,0,0,0)),(-2,(0,-1,-1,0,-1,0)),(4,(1,0,0,0,-1,1)),(4,(-1,-1,0,0,0,0)),(-2,(0,-1,0,0,-1,1)),(244,(1,0,0,0,-1,0)),(244,(-1,-1,0,0,0,0)),(-122,(0,-1,0,0,-1,0)),(4,(1,0,0,0,-1,-1)),(4,(-1,-1,0,0,0,0)),(-2,(0,-1,0,0,-1,-1)),(4,(1,-1,0,0,-1,0)),(4,(-1,0,1,0,0,0)),(-2,(0,-1,1,0,-1,0)),(1990,(0,0,0,0,0,-1)),(108,(1,0,0,0,-1,1)),(1346,(1,0,0,0,-1,0)),(108,(1,0,0,0,-1,-1)),(476,(0,0,0,-1,0,0)),(190,(0,0,0,-1,0,-1))]
def typedRowShape32_93 : LPoly := [(152,(1,0,0,-1,-1,0)),(32,(1,0,0,-1,-1,-1)),(80,(-1,0,1,0,1,0)),(12,(-1,0,1,0,1,-1)),(1990,(0,0,1,0,0,0)),(330,(0,0,1,0,0,-1))]
def SixPartition32R9QLRRaw : LPoly := (typedRowShape32_92++typedRowShape32_93)
def typedRowShape32_94 : LPoly := [(1990,(0,0,0,0,0,1)),(476,(0,0,0,1,0,0)),(190,(0,0,0,1,0,1)),(330,(0,0,1,0,0,-1)),(1990,(0,0,1,0,0,0)),(-2,(0,1,-1,0,1,0)),(-2,(0,1,0,0,1,-1)),(-122,(0,1,0,0,1,0)),(-2,(0,1,0,0,1,1)),(-2,(0,1,1,0,1,0)),(4,(1,-1,0,0,-1,0)),(80,(1,0,-1,0,-1,0)),(12,(1,0,-1,0,-1,1)),(4,(1,0,-1,0,0,0)),(32,(1,0,0,-1,-1,-1)),(152,(1,0,0,-1,-1,0)),(112,(1,0,0,0,-1,-1)),(1590,(1,0,0,0,-1,0)),(112,(1,0,0,0,-1,1)),(4,(1,0,1,0,0,0))]
def typedRowShape32_95 : LPoly := [(252,(1,1,0,0,0,0))]
def SixPartition32R9QLRVal : LPoly := (typedRowShape32_94++typedRowShape32_95)

def SixPartition32R9QLRaw : LPoly := SixPartition32R9QLLRaw++SixPartition32R9QLRRaw
def typedRowShape32_96 : LPoly := [(1990,(0,0,0,0,0,1)),(128,(0,0,0,0,1,0)),(740,(0,0,0,1,0,0)),(206,(0,0,0,1,0,1)),(-48,(0,0,0,1,1,0)),(-8,(0,0,0,1,1,1)),(-8,(0,0,1,-1,-1,0)),(-84,(0,0,1,-1,0,-1)),(16,(0,0,1,-1,0,0)),(546,(0,0,1,0,0,-1)),(1990,(0,0,1,0,0,0)),(-2,(0,1,-1,0,1,0)),(-2,(0,1,-1,1,0,1)),(4,(0,1,0,-1,0,0)),(-2,(0,1,0,0,1,-1)),(-122,(0,1,0,0,1,0)),(-2,(0,1,0,0,1,1)),(4,(0,1,0,1,0,0)),(-2,(0,1,1,-1,0,-1)),(-2,(0,1,1,0,1,0))]
def typedRowShape32_97 : LPoly := [(8,(1,-1,0,0,-1,0)),(80,(1,0,-1,0,-1,0)),(12,(1,0,-1,0,-1,1)),(4,(1,0,-1,0,0,0)),(-10,(1,0,-1,1,0,1)),(32,(1,0,0,-1,-1,-1)),(172,(1,0,0,-1,-1,0)),(112,(1,0,0,0,-1,-1)),(1590,(1,0,0,0,-1,0)),(112,(1,0,0,0,-1,1)),(20,(1,0,0,1,0,0)),(-10,(1,0,1,-1,-1,-1)),(4,(1,0,1,0,0,0)),(252,(1,1,0,0,0,0))]
def SixPartition32R9QLVal : LPoly := (typedRowShape32_96++typedRowShape32_97)

def typedRowShape32_98 : LPoly := [(80,(1,0,1,0,-1,0)),(12,(1,0,1,0,-1,-1)),(190,(0,0,1,-1,0,0)),(32,(1,0,1,-1,-1,0)),(8,(0,-1,-1,1,0,0)),(12,(0,-1,-1,0,0,1)),(104,(0,-1,-1,0,0,0)),(10,(1,-1,-1,0,-1,0)),(8,(0,-1,0,1,0,1)),(56,(0,-1,0,1,0,0)),(104,(0,-1,0,0,0,1)),(1852,(0,-1,0,0,0,0)),(104,(0,-1,0,0,0,-1)),(12,(1,-1,0,0,-1,1)),(404,(1,-1,0,0,-1,0)),(12,(1,-1,0,0,-1,-1)),(56,(0,-1,0,-1,0,0)),(8,(0,-1,0,-1,0,-1)),(32,(1,-1,0,-1,-1,0)),(2,(1,-1,0,-1,-1,-1))]
def typedRowShape32_99 : LPoly := [(104,(0,-1,1,0,0,0)),(12,(0,-1,1,0,0,-1)),(10,(1,-1,1,0,-1,0)),(8,(0,-1,1,-1,0,0)),(2,(1,-1,1,-1,-1,0)),(12,(-1,0,-1,0,0,1))]
def SixPartition32R9QRLRaw : LPoly := (typedRowShape32_98++typedRowShape32_99)
def typedRowShape32_100 : LPoly := [(190,(0,0,1,-1,0,0)),(104,(0,1,-1,0,0,0)),(12,(0,1,-1,0,0,1)),(8,(0,1,-1,1,0,0)),(8,(0,1,0,-1,0,-1)),(56,(0,1,0,-1,0,0)),(104,(0,1,0,0,0,-1)),(1852,(0,1,0,0,0,0)),(104,(0,1,0,0,0,1)),(56,(0,1,0,1,0,0)),(8,(0,1,0,1,0,1)),(8,(0,1,1,-1,0,0)),(12,(0,1,1,0,0,-1)),(104,(0,1,1,0,0,0)),(10,(1,-1,-1,0,-1,0)),(2,(1,-1,0,-1,-1,-1)),(32,(1,-1,0,-1,-1,0)),(12,(1,-1,0,0,-1,-1)),(404,(1,-1,0,0,-1,0)),(12,(1,-1,0,0,-1,1))]
def typedRowShape32_101 : LPoly := [(2,(1,-1,1,-1,-1,0)),(10,(1,-1,1,0,-1,0)),(32,(1,0,1,-1,-1,0)),(12,(1,0,1,0,-1,-1)),(80,(1,0,1,0,-1,0)),(12,(1,0,1,0,0,-1))]
def SixPartition32R9QRLVal : LPoly := (typedRowShape32_100++typedRowShape32_101)

def typedRowShape32_102 : LPoly := [(108,(-1,0,-1,0,0,0)),(10,(0,0,-1,0,-1,0)),(80,(-1,0,0,0,0,1)),(1590,(-1,0,0,0,0,0)),(80,(-1,0,0,0,0,-1)),(10,(0,0,0,0,-1,1)),(178,(0,0,0,0,-1,0)),(10,(0,0,0,0,-1,-1)),(152,(-1,0,0,-1,0,0)),(32,(-1,0,0,-1,0,-1)),(108,(-1,0,1,0,0,0)),(12,(-1,0,1,0,0,-1)),(10,(0,0,1,0,-1,0)),(32,(-1,0,1,-1,0,0)),(2,(0,0,1,-1,-1,-1)),(12,(-1,-1,-1,0,0,0)),(10,(-1,-1,0,0,0,1)),(160,(-1,-1,0,0,0,0)),(10,(-1,-1,0,0,0,-1)),(32,(-1,-1,0,-1,0,0))]
def typedRowShape32_103 : LPoly := [(2,(-1,-1,0,-1,0,-1)),(32,(0,-1,0,-1,-1,0)),(2,(0,-1,0,-1,-1,-1)),(12,(-1,-1,1,0,0,0)),(2,(-1,-1,1,-1,0,0)),(2,(0,-1,1,-1,-1,0))]
def SixPartition32R9QRRRaw : LPoly := (typedRowShape32_102++typedRowShape32_103)
def typedRowShape32_104 : LPoly := [(10,(0,0,0,0,1,-1)),(178,(0,0,0,0,1,0)),(10,(0,0,0,0,1,1)),(2,(0,0,1,-1,-1,-1)),(10,(0,0,1,0,-1,0)),(10,(0,0,1,0,1,0)),(2,(0,1,-1,1,1,0)),(32,(0,1,0,1,1,0)),(2,(0,1,0,1,1,1)),(108,(1,0,-1,0,0,0)),(12,(1,0,-1,0,0,1)),(32,(1,0,-1,1,0,0)),(80,(1,0,0,0,0,-1)),(1590,(1,0,0,0,0,0)),(80,(1,0,0,0,0,1)),(152,(1,0,0,1,0,0)),(32,(1,0,0,1,0,1)),(108,(1,0,1,0,0,0)),(12,(1,1,-1,0,0,0)),(2,(1,1,-1,1,0,0))]
def typedRowShape32_105 : LPoly := [(10,(1,1,0,0,0,-1)),(160,(1,1,0,0,0,0)),(10,(1,1,0,0,0,1)),(32,(1,1,0,1,0,0)),(2,(1,1,0,1,0,1)),(12,(1,1,1,0,0,0))]
def SixPartition32R9QRRVal : LPoly := (typedRowShape32_104++typedRowShape32_105)

def SixPartition32R9QRRaw : LPoly := SixPartition32R9QRLRaw++SixPartition32R9QRRRaw
def typedRowShape32_106 : LPoly := [(10,(0,0,0,0,1,-1)),(178,(0,0,0,0,1,0)),(10,(0,0,0,0,1,1)),(2,(0,0,1,-1,-1,-1)),(190,(0,0,1,-1,0,0)),(10,(0,0,1,0,-1,0)),(10,(0,0,1,0,1,0)),(104,(0,1,-1,0,0,0)),(12,(0,1,-1,0,0,1)),(8,(0,1,-1,1,0,0)),(2,(0,1,-1,1,1,0)),(8,(0,1,0,-1,0,-1)),(56,(0,1,0,-1,0,0)),(104,(0,1,0,0,0,-1)),(1852,(0,1,0,0,0,0)),(104,(0,1,0,0,0,1)),(56,(0,1,0,1,0,0)),(8,(0,1,0,1,0,1)),(32,(0,1,0,1,1,0)),(2,(0,1,0,1,1,1))]
def typedRowShape32_107 : LPoly := [(8,(0,1,1,-1,0,0)),(12,(0,1,1,0,0,-1)),(104,(0,1,1,0,0,0)),(10,(1,-1,-1,0,-1,0)),(2,(1,-1,0,-1,-1,-1)),(32,(1,-1,0,-1,-1,0)),(12,(1,-1,0,0,-1,-1)),(404,(1,-1,0,0,-1,0)),(12,(1,-1,0,0,-1,1)),(2,(1,-1,1,-1,-1,0)),(10,(1,-1,1,0,-1,0)),(108,(1,0,-1,0,0,0)),(12,(1,0,-1,0,0,1)),(32,(1,0,-1,1,0,0)),(80,(1,0,0,0,0,-1)),(1590,(1,0,0,0,0,0)),(80,(1,0,0,0,0,1)),(152,(1,0,0,1,0,0)),(32,(1,0,0,1,0,1)),(32,(1,0,1,-1,-1,0))]
def typedRowShape32_108 : LPoly := [(12,(1,0,1,0,-1,-1)),(80,(1,0,1,0,-1,0)),(12,(1,0,1,0,0,-1)),(108,(1,0,1,0,0,0)),(12,(1,1,-1,0,0,0)),(2,(1,1,-1,1,0,0)),(10,(1,1,0,0,0,-1)),(160,(1,1,0,0,0,0)),(10,(1,1,0,0,0,1)),(32,(1,1,0,1,0,0)),(2,(1,1,0,1,0,1)),(12,(1,1,1,0,0,0))]
def SixPartition32R9QRVal : LPoly := (typedRowShape32_106++(typedRowShape32_107++typedRowShape32_108))

def SixPartition32R9QRaw : LPoly := SixPartition32R9QLRaw++SixPartition32R9QRRaw
def typedRowShape32_109 : LPoly := [(1990,(0,0,0,0,0,1)),(10,(0,0,0,0,1,-1)),(306,(0,0,0,0,1,0)),(10,(0,0,0,0,1,1)),(740,(0,0,0,1,0,0)),(206,(0,0,0,1,0,1)),(-48,(0,0,0,1,1,0)),(-8,(0,0,0,1,1,1)),(2,(0,0,1,-1,-1,-1)),(-8,(0,0,1,-1,-1,0)),(-84,(0,0,1,-1,0,-1)),(206,(0,0,1,-1,0,0)),(10,(0,0,1,0,-1,0)),(546,(0,0,1,0,0,-1)),(1990,(0,0,1,0,0,0)),(10,(0,0,1,0,1,0)),(104,(0,1,-1,0,0,0)),(12,(0,1,-1,0,0,1)),(-2,(0,1,-1,0,1,0)),(8,(0,1,-1,1,0,0))]
def typedRowShape32_110 : LPoly := [(-2,(0,1,-1,1,0,1)),(2,(0,1,-1,1,1,0)),(8,(0,1,0,-1,0,-1)),(60,(0,1,0,-1,0,0)),(104,(0,1,0,0,0,-1)),(1852,(0,1,0,0,0,0)),(104,(0,1,0,0,0,1)),(-2,(0,1,0,0,1,-1)),(-122,(0,1,0,0,1,0)),(-2,(0,1,0,0,1,1)),(60,(0,1,0,1,0,0)),(8,(0,1,0,1,0,1)),(32,(0,1,0,1,1,0)),(2,(0,1,0,1,1,1)),(-2,(0,1,1,-1,0,-1)),(8,(0,1,1,-1,0,0)),(12,(0,1,1,0,0,-1)),(104,(0,1,1,0,0,0)),(-2,(0,1,1,0,1,0)),(10,(1,-1,-1,0,-1,0))]
def typedRowShape32_111 : LPoly := [(2,(1,-1,0,-1,-1,-1)),(32,(1,-1,0,-1,-1,0)),(12,(1,-1,0,0,-1,-1)),(412,(1,-1,0,0,-1,0)),(12,(1,-1,0,0,-1,1)),(2,(1,-1,1,-1,-1,0)),(10,(1,-1,1,0,-1,0)),(80,(1,0,-1,0,-1,0)),(12,(1,0,-1,0,-1,1)),(112,(1,0,-1,0,0,0)),(12,(1,0,-1,0,0,1)),(32,(1,0,-1,1,0,0)),(-10,(1,0,-1,1,0,1)),(32,(1,0,0,-1,-1,-1)),(172,(1,0,0,-1,-1,0)),(112,(1,0,0,0,-1,-1)),(1590,(1,0,0,0,-1,0)),(112,(1,0,0,0,-1,1)),(80,(1,0,0,0,0,-1)),(1590,(1,0,0,0,0,0))]
def typedRowShape32_112 : LPoly := [(80,(1,0,0,0,0,1)),(172,(1,0,0,1,0,0)),(32,(1,0,0,1,0,1)),(-10,(1,0,1,-1,-1,-1)),(32,(1,0,1,-1,-1,0)),(12,(1,0,1,0,-1,-1)),(80,(1,0,1,0,-1,0)),(12,(1,0,1,0,0,-1)),(112,(1,0,1,0,0,0)),(12,(1,1,-1,0,0,0)),(2,(1,1,-1,1,0,0)),(10,(1,1,0,0,0,-1)),(412,(1,1,0,0,0,0)),(10,(1,1,0,0,0,1)),(32,(1,1,0,1,0,0)),(2,(1,1,0,1,0,1)),(12,(1,1,1,0,0,0))]
def SixPartition32R9QVal : LPoly := ((typedRowShape32_109++typedRowShape32_110)++(typedRowShape32_111++typedRowShape32_112))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R9PLLLEq : normGapFuel 152 SixPartition32R9PLLLRaw = SixPartition32R9PLLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R9PLLREq : normGapFuel 152 SixPartition32R9PLLRRaw = SixPartition32R9PLLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R9PLLEq : normGapFuel 153 SixPartition32R9PLLRaw = SixPartition32R9PLLVal := by
  change addLP (normGapFuel 152 SixPartition32R9PLLLRaw) (normGapFuel 152 SixPartition32R9PLLRRaw) = SixPartition32R9PLLVal
  rw [SixPartition32R9PLLLEq,SixPartition32R9PLLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R9PLRLEq : normGapFuel 152 SixPartition32R9PLRLRaw = SixPartition32R9PLRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R9PLRREq : normGapFuel 152 SixPartition32R9PLRRRaw = SixPartition32R9PLRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R9PLREq : normGapFuel 153 SixPartition32R9PLRRaw = SixPartition32R9PLRVal := by
  change addLP (normGapFuel 152 SixPartition32R9PLRLRaw) (normGapFuel 152 SixPartition32R9PLRRRaw) = SixPartition32R9PLRVal
  rw [SixPartition32R9PLRLEq,SixPartition32R9PLRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R9PLEq : normGapFuel 154 SixPartition32R9PLRaw = SixPartition32R9PLVal := by
  change addLP (normGapFuel 153 SixPartition32R9PLLRaw) (normGapFuel 153 SixPartition32R9PLRRaw) = SixPartition32R9PLVal
  rw [SixPartition32R9PLLEq,SixPartition32R9PLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R9PRLLEq : normGapFuel 152 SixPartition32R9PRLLRaw = SixPartition32R9PRLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R9PRLREq : normGapFuel 152 SixPartition32R9PRLRRaw = SixPartition32R9PRLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R9PRLEq : normGapFuel 153 SixPartition32R9PRLRaw = SixPartition32R9PRLVal := by
  change addLP (normGapFuel 152 SixPartition32R9PRLLRaw) (normGapFuel 152 SixPartition32R9PRLRRaw) = SixPartition32R9PRLVal
  rw [SixPartition32R9PRLLEq,SixPartition32R9PRLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R9PRRLEq : normGapFuel 152 SixPartition32R9PRRLRaw = SixPartition32R9PRRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R9PRRREq : normGapFuel 152 SixPartition32R9PRRRRaw = SixPartition32R9PRRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R9PRREq : normGapFuel 153 SixPartition32R9PRRRaw = SixPartition32R9PRRVal := by
  change addLP (normGapFuel 152 SixPartition32R9PRRLRaw) (normGapFuel 152 SixPartition32R9PRRRRaw) = SixPartition32R9PRRVal
  rw [SixPartition32R9PRRLEq,SixPartition32R9PRRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R9PREq : normGapFuel 154 SixPartition32R9PRRaw = SixPartition32R9PRVal := by
  change addLP (normGapFuel 153 SixPartition32R9PRLRaw) (normGapFuel 153 SixPartition32R9PRRRaw) = SixPartition32R9PRVal
  rw [SixPartition32R9PRLEq,SixPartition32R9PRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R9PEq : normGapFuel 155 SixPartition32R9PRaw = SixPartition32R9PVal := by
  change addLP (normGapFuel 154 SixPartition32R9PLRaw) (normGapFuel 154 SixPartition32R9PRRaw) = SixPartition32R9PVal
  rw [SixPartition32R9PLEq,SixPartition32R9PREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R9QLLEq : normGapFuel 101 SixPartition32R9QLLRaw = SixPartition32R9QLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R9QLREq : normGapFuel 101 SixPartition32R9QLRRaw = SixPartition32R9QLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R9QLEq : normGapFuel 102 SixPartition32R9QLRaw = SixPartition32R9QLVal := by
  change addLP (normGapFuel 101 SixPartition32R9QLLRaw) (normGapFuel 101 SixPartition32R9QLRRaw) = SixPartition32R9QLVal
  rw [SixPartition32R9QLLEq,SixPartition32R9QLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R9QRLEq : normGapFuel 101 SixPartition32R9QRLRaw = SixPartition32R9QRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R9QRREq : normGapFuel 101 SixPartition32R9QRRRaw = SixPartition32R9QRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R9QREq : normGapFuel 102 SixPartition32R9QRRaw = SixPartition32R9QRVal := by
  change addLP (normGapFuel 101 SixPartition32R9QRLRaw) (normGapFuel 101 SixPartition32R9QRRRaw) = SixPartition32R9QRVal
  rw [SixPartition32R9QRLEq,SixPartition32R9QRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R9QEq : normGapFuel 103 SixPartition32R9QRaw = SixPartition32R9QVal := by
  change addLP (normGapFuel 102 SixPartition32R9QLRaw) (normGapFuel 102 SixPartition32R9QRRaw) = SixPartition32R9QVal
  rw [SixPartition32R9QLEq,SixPartition32R9QREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap32CompRow9 : normGapLP SixGap32Row9=normGapLP (compLP SixGap32CertRow9.1 SixGap32CertRow9.2) := by
  change normGapFuel 155 SixPartition32R9PRaw=normGapFuel 103 SixPartition32R9QRaw
  rw [SixPartition32R9PEq,SixPartition32R9QEq]
  rfl

def typedRowShape32_113 : LPoly := [(10,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,0,0,1)),(3,(-1,-1,0,-1,0,-1)),(14,(-1,-1,0,-1,0,0)),(7,(-1,-1,0,0,0,-1)),(99,(-1,-1,0,0,0,0)),(7,(-1,-1,0,0,0,1)),(-1,(-1,-1,1,-1,0,-1)),(3,(-1,-1,1,-1,0,0)),(1,(-1,-1,1,0,0,-1)),(10,(-1,-1,1,0,0,0)),(35,(-1,0,-1,0,0,0)),(10,(-1,0,-1,0,0,1)),(22,(-1,0,-1,0,1,0)),(10,(-1,0,-1,0,1,1)),(13,(-1,0,-1,1,1,0)),(-6,(-1,0,-1,1,1,1)),(13,(-1,0,0,-1,0,-1)),(34,(-1,0,0,-1,0,0)),(22,(-1,0,0,0,0,-1))]
def typedRowShape32_114 : LPoly := [(223,(-1,0,0,0,0,0)),(22,(-1,0,0,0,0,1)),(35,(-1,0,0,0,1,-1)),(223,(-1,0,0,0,1,0)),(35,(-1,0,0,0,1,1)),(34,(-1,0,0,1,1,0)),(13,(-1,0,0,1,1,1)),(-6,(-1,0,1,-1,0,-1)),(13,(-1,0,1,-1,0,0)),(10,(-1,0,1,0,0,-1)),(35,(-1,0,1,0,0,0)),(10,(-1,0,1,0,1,-1)),(22,(-1,0,1,0,1,0)),(7,(-1,1,-1,0,1,0)),(1,(-1,1,-1,0,1,1)),(3,(-1,1,-1,1,1,0)),(-1,(-1,1,-1,1,1,1)),(10,(-1,1,0,0,1,-1)),(99,(-1,1,0,0,1,0)),(10,(-1,1,0,0,1,1))]
def typedRowShape32_115 : LPoly := [(14,(-1,1,0,1,1,0)),(3,(-1,1,0,1,1,1)),(1,(-1,1,1,0,1,-1)),(7,(-1,1,1,0,1,0)),(-3,(0,-1,-1,0,-1,0)),(31,(0,-1,-1,0,0,0)),(10,(0,-1,-1,0,0,1)),(5,(0,-1,-1,1,0,0)),(-2,(0,-1,-1,1,0,1)),(3,(0,-1,0,-1,-1,-1)),(14,(0,-1,0,-1,-1,0)),(5,(0,-1,0,-1,0,-1)),(18,(0,-1,0,-1,0,0)),(-3,(0,-1,0,0,-1,-1)),(-31,(0,-1,0,0,-1,0)),(-3,(0,-1,0,0,-1,1)),(31,(0,-1,0,0,0,-1)),(272,(0,-1,0,0,0,0)),(31,(0,-1,0,0,0,1)),(18,(0,-1,0,1,0,0))]
def typedRowShape32_116 : LPoly := [(5,(0,-1,0,1,0,1)),(-1,(0,-1,1,-1,-1,-1)),(3,(0,-1,1,-1,-1,0)),(-2,(0,-1,1,-1,0,-1)),(5,(0,-1,1,-1,0,0)),(-3,(0,-1,1,0,-1,0)),(10,(0,-1,1,0,0,-1)),(31,(0,-1,1,0,0,0)),(7,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,-1,1)),(286,(0,0,-1,0,0,0)),(141,(0,0,-1,0,0,1)),(7,(0,0,-1,0,1,0)),(1,(0,0,-1,0,1,1)),(40,(0,0,-1,1,0,0)),(-19,(0,0,-1,1,0,1)),(-4,(0,0,-1,1,1,0)),(2,(0,0,-1,1,1,1)),(-4,(0,0,0,-1,-1,-1)),(-8,(0,0,0,-1,-1,0))]
def typedRowShape32_117 : LPoly := [(40,(0,0,0,-1,0,-1)),(96,(0,0,0,-1,0,0)),(7,(0,0,0,0,-1,-1)),(65,(0,0,0,0,-1,0)),(7,(0,0,0,0,-1,1)),(286,(0,0,0,0,0,-1)),(1835,(0,0,0,0,0,0)),(286,(0,0,0,0,0,1)),(7,(0,0,0,0,1,-1)),(65,(0,0,0,0,1,0)),(7,(0,0,0,0,1,1)),(96,(0,0,0,1,0,0)),(40,(0,0,0,1,0,1)),(-8,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(2,(0,0,1,-1,-1,-1)),(-4,(0,0,1,-1,-1,0)),(-19,(0,0,1,-1,0,-1)),(40,(0,0,1,-1,0,0)),(1,(0,0,1,0,-1,-1))]
def typedRowShape32_118 : LPoly := [(7,(0,0,1,0,-1,0)),(141,(0,0,1,0,0,-1)),(286,(0,0,1,0,0,0)),(1,(0,0,1,0,1,-1)),(7,(0,0,1,0,1,0)),(31,(0,1,-1,0,0,0)),(10,(0,1,-1,0,0,1)),(-3,(0,1,-1,0,1,0)),(5,(0,1,-1,1,0,0)),(-2,(0,1,-1,1,0,1)),(3,(0,1,-1,1,1,0)),(-1,(0,1,-1,1,1,1)),(5,(0,1,0,-1,0,-1)),(18,(0,1,0,-1,0,0)),(31,(0,1,0,0,0,-1)),(272,(0,1,0,0,0,0)),(31,(0,1,0,0,0,1)),(-3,(0,1,0,0,1,-1)),(-31,(0,1,0,0,1,0)),(-3,(0,1,0,0,1,1))]
def typedRowShape32_119 : LPoly := [(18,(0,1,0,1,0,0)),(5,(0,1,0,1,0,1)),(14,(0,1,0,1,1,0)),(3,(0,1,0,1,1,1)),(-2,(0,1,1,-1,0,-1)),(5,(0,1,1,-1,0,0)),(10,(0,1,1,0,0,-1)),(31,(0,1,1,0,0,0)),(-3,(0,1,1,0,1,0)),(7,(1,-1,-1,0,-1,0)),(1,(1,-1,-1,0,-1,1)),(3,(1,-1,0,-1,-1,-1)),(14,(1,-1,0,-1,-1,0)),(10,(1,-1,0,0,-1,-1)),(99,(1,-1,0,0,-1,0)),(10,(1,-1,0,0,-1,1)),(-1,(1,-1,1,-1,-1,-1)),(3,(1,-1,1,-1,-1,0)),(1,(1,-1,1,0,-1,-1)),(7,(1,-1,1,0,-1,0))]
def typedRowShape32_120 : LPoly := [(22,(1,0,-1,0,-1,0)),(10,(1,0,-1,0,-1,1)),(35,(1,0,-1,0,0,0)),(10,(1,0,-1,0,0,1)),(13,(1,0,-1,1,0,0)),(-6,(1,0,-1,1,0,1)),(13,(1,0,0,-1,-1,-1)),(34,(1,0,0,-1,-1,0)),(35,(1,0,0,0,-1,-1)),(223,(1,0,0,0,-1,0)),(35,(1,0,0,0,-1,1)),(22,(1,0,0,0,0,-1)),(223,(1,0,0,0,0,0)),(22,(1,0,0,0,0,1)),(34,(1,0,0,1,0,0)),(13,(1,0,0,1,0,1)),(-6,(1,0,1,-1,-1,-1)),(13,(1,0,1,-1,-1,0)),(10,(1,0,1,0,-1,-1)),(22,(1,0,1,0,-1,0))]
def typedRowShape32_121 : LPoly := [(10,(1,0,1,0,0,-1)),(35,(1,0,1,0,0,0)),(10,(1,1,-1,0,0,0)),(1,(1,1,-1,0,0,1)),(3,(1,1,-1,1,0,0)),(-1,(1,1,-1,1,0,1)),(7,(1,1,0,0,0,-1)),(99,(1,1,0,0,0,0)),(7,(1,1,0,0,0,1)),(14,(1,1,0,1,0,0)),(3,(1,1,0,1,0,1)),(1,(1,1,1,0,0,-1)),(10,(1,1,1,0,0,0))]
def SixGap32Row10 : LPoly := (((typedRowShape32_113++typedRowShape32_114)++(typedRowShape32_115++typedRowShape32_116))++((typedRowShape32_117++typedRowShape32_118)++(typedRowShape32_119++(typedRowShape32_120++typedRowShape32_121))))
def typedRowShape32_122 : CompList := [(38,(0,0,0,-1,0,0),(0,0,1,0,0,-1)),(12,(1,0,0,-1,-1,0),(0,0,1,0,0,-1)),(4,(0,0,-1,0,0,1),(0,-1,0,1,0,0)),(4,(0,0,1,0,0,-1),(0,-1,0,-1,0,0)),(2,(0,0,1,0,0,-1),(1,-1,0,-1,-1,0)),(16,(1,0,0,0,-1,0),(-1,0,0,-1,0,0)),(8,(1,0,0,0,-1,-1),(-1,0,0,-1,0,0)),(2,(0,0,0,0,0,-1),(-1,0,1,-1,0,0)),(10,(0,0,0,-1,0,0),(-1,0,1,0,0,-1)),(8,(1,0,0,-1,-1,0),(-1,0,1,0,0,0)),(6,(1,-1,0,0,-1,0),(-1,0,-1,0,0,0)),(6,(1,0,0,0,-1,1),(-1,-1,0,0,0,0)),(62,(1,-1,0,0,-1,0),(-1,0,0,0,0,0)),(6,(1,0,0,0,-1,-1),(-1,-1,0,0,0,0))]
def typedRowShape32_123 : CompList := [(6,(1,-1,0,0,-1,0),(-1,0,1,0,0,0)),(2,(0,0,1,0,0,-1),(-1,-1,0,-1,0,0)),(2,(1,0,1,0,-1,-1),(-1,-1,0,-1,0,0))]
def typedRowShape32_124 : Residual := [(568,(0,0,0,0,0,-1)),(58,(1,0,0,0,-1,1)),(414,(1,0,0,0,-1,0)),(42,(1,0,0,0,-1,-1)),(96,(0,0,0,-1,0,0)),(80,(0,0,0,-1,0,-1)),(28,(1,0,0,-1,-1,0)),(26,(1,0,0,-1,-1,-1)),(44,(-1,0,1,0,1,0)),(20,(-1,0,1,0,1,-1)),(572,(0,0,1,0,0,0)),(158,(0,0,1,0,0,-1)),(44,(1,0,1,0,-1,0)),(16,(1,0,1,0,-1,-1)),(80,(0,0,1,-1,0,0)),(26,(1,0,1,-1,-1,0)),(10,(0,-1,-1,1,0,0)),(20,(0,-1,-1,0,0,1)),(62,(0,-1,-1,0,0,0)),(2,(1,-1,-1,0,-1,1))]
def typedRowShape32_125 : Residual := [(14,(1,-1,-1,0,-1,0)),(10,(0,-1,0,1,0,1)),(28,(0,-1,0,1,0,0)),(62,(0,-1,0,0,0,1)),(544,(0,-1,0,0,0,0)),(62,(0,-1,0,0,0,-1)),(20,(1,-1,0,0,-1,1)),(50,(1,-1,0,0,-1,0)),(20,(1,-1,0,0,-1,-1)),(28,(0,-1,0,-1,0,0)),(10,(0,-1,0,-1,0,-1)),(24,(1,-1,0,-1,-1,0)),(6,(1,-1,0,-1,-1,-1)),(62,(0,-1,1,0,0,0)),(20,(0,-1,1,0,0,-1)),(14,(1,-1,1,0,-1,0)),(2,(1,-1,1,0,-1,-1)),(10,(0,-1,1,-1,0,0)),(6,(1,-1,1,-1,-1,0)),(20,(-1,0,-1,0,0,1))]
def typedRowShape32_126 : Residual := [(58,(-1,0,-1,0,0,0)),(2,(0,0,-1,0,-1,1)),(14,(0,0,-1,0,-1,0)),(44,(-1,0,0,0,0,1)),(322,(-1,0,0,0,0,0)),(44,(-1,0,0,0,0,-1)),(14,(0,0,0,0,-1,1)),(130,(0,0,0,0,-1,0)),(14,(0,0,0,0,-1,-1)),(20,(-1,0,0,-1,0,0)),(26,(-1,0,0,-1,0,-1)),(42,(-1,0,1,0,0,0)),(14,(0,0,1,0,-1,0)),(2,(0,0,1,0,-1,-1)),(22,(-1,0,1,-1,0,0)),(4,(0,0,1,-1,-1,-1)),(2,(-1,-1,-1,0,0,1)),(20,(-1,-1,-1,0,0,0)),(14,(-1,-1,0,0,0,1)),(174,(-1,-1,0,0,0,0))]
def typedRowShape32_127 : Residual := [(14,(-1,-1,0,0,0,-1)),(20,(-1,-1,0,-1,0,0)),(6,(-1,-1,0,-1,0,-1)),(28,(0,-1,0,-1,-1,0)),(6,(0,-1,0,-1,-1,-1)),(20,(-1,-1,1,0,0,0)),(2,(-1,-1,1,0,0,-1)),(6,(-1,-1,1,-1,0,0)),(6,(0,-1,1,-1,-1,0))]
def SixGap32CertRow10 : CertRow := ((typedRowShape32_122++typedRowShape32_123),((typedRowShape32_124++typedRowShape32_125)++(typedRowShape32_126++typedRowShape32_127)))
def typedRowShape32_128 : LPoly := [(10,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,0,0,1)),(3,(-1,-1,0,-1,0,-1)),(14,(-1,-1,0,-1,0,0)),(7,(-1,-1,0,0,0,-1)),(99,(-1,-1,0,0,0,0)),(7,(-1,-1,0,0,0,1)),(-1,(-1,-1,1,-1,0,-1)),(3,(-1,-1,1,-1,0,0)),(1,(-1,-1,1,0,0,-1)),(10,(-1,-1,1,0,0,0)),(35,(-1,0,-1,0,0,0)),(10,(-1,0,-1,0,0,1)),(22,(-1,0,-1,0,1,0)),(10,(-1,0,-1,0,1,1)),(13,(-1,0,-1,1,1,0)),(-6,(-1,0,-1,1,1,1)),(13,(-1,0,0,-1,0,-1)),(34,(-1,0,0,-1,0,0)),(22,(-1,0,0,0,0,-1))]
def typedRowShape32_129 : LPoly := [(223,(-1,0,0,0,0,0))]
def SixPartition32R10PLLLRaw : LPoly := (typedRowShape32_128++typedRowShape32_129)
def typedRowShape32_130 : LPoly := [(223,(1,0,0,0,0,0)),(22,(1,0,0,0,0,1)),(34,(1,0,0,1,0,0)),(13,(1,0,0,1,0,1)),(-6,(1,0,1,-1,-1,-1)),(13,(1,0,1,-1,-1,0)),(10,(1,0,1,0,-1,-1)),(22,(1,0,1,0,-1,0)),(10,(1,0,1,0,0,-1)),(35,(1,0,1,0,0,0)),(10,(1,1,-1,0,0,0)),(1,(1,1,-1,0,0,1)),(3,(1,1,-1,1,0,0)),(-1,(1,1,-1,1,0,1)),(7,(1,1,0,0,0,-1)),(99,(1,1,0,0,0,0)),(7,(1,1,0,0,0,1)),(14,(1,1,0,1,0,0)),(3,(1,1,0,1,0,1)),(1,(1,1,1,0,0,-1))]
def typedRowShape32_131 : LPoly := [(10,(1,1,1,0,0,0))]
def SixPartition32R10PLLLVal : LPoly := (typedRowShape32_130++typedRowShape32_131)

def typedRowShape32_132 : LPoly := [(22,(-1,0,0,0,0,1)),(35,(-1,0,0,0,1,-1)),(223,(-1,0,0,0,1,0)),(35,(-1,0,0,0,1,1)),(34,(-1,0,0,1,1,0)),(13,(-1,0,0,1,1,1)),(-6,(-1,0,1,-1,0,-1)),(13,(-1,0,1,-1,0,0)),(10,(-1,0,1,0,0,-1)),(35,(-1,0,1,0,0,0)),(10,(-1,0,1,0,1,-1)),(22,(-1,0,1,0,1,0)),(7,(-1,1,-1,0,1,0)),(1,(-1,1,-1,0,1,1)),(3,(-1,1,-1,1,1,0)),(-1,(-1,1,-1,1,1,1)),(10,(-1,1,0,0,1,-1)),(99,(-1,1,0,0,1,0)),(10,(-1,1,0,0,1,1)),(14,(-1,1,0,1,1,0))]
def typedRowShape32_133 : LPoly := [(3,(-1,1,0,1,1,1)),(1,(-1,1,1,0,1,-1))]
def SixPartition32R10PLLRRaw : LPoly := (typedRowShape32_132++typedRowShape32_133)
def typedRowShape32_134 : LPoly := [(1,(1,-1,-1,0,-1,1)),(3,(1,-1,0,-1,-1,-1)),(14,(1,-1,0,-1,-1,0)),(10,(1,-1,0,0,-1,-1)),(99,(1,-1,0,0,-1,0)),(10,(1,-1,0,0,-1,1)),(-1,(1,-1,1,-1,-1,-1)),(3,(1,-1,1,-1,-1,0)),(1,(1,-1,1,0,-1,-1)),(7,(1,-1,1,0,-1,0)),(22,(1,0,-1,0,-1,0)),(10,(1,0,-1,0,-1,1)),(35,(1,0,-1,0,0,0)),(10,(1,0,-1,0,0,1)),(13,(1,0,-1,1,0,0)),(-6,(1,0,-1,1,0,1)),(13,(1,0,0,-1,-1,-1)),(34,(1,0,0,-1,-1,0)),(35,(1,0,0,0,-1,-1)),(223,(1,0,0,0,-1,0))]
def typedRowShape32_135 : LPoly := [(35,(1,0,0,0,-1,1)),(22,(1,0,0,0,0,-1))]
def SixPartition32R10PLLRVal : LPoly := (typedRowShape32_134++typedRowShape32_135)

def SixPartition32R10PLLRaw : LPoly := SixPartition32R10PLLLRaw++SixPartition32R10PLLRRaw
def typedRowShape32_136 : LPoly := [(1,(1,-1,-1,0,-1,1)),(3,(1,-1,0,-1,-1,-1)),(14,(1,-1,0,-1,-1,0)),(10,(1,-1,0,0,-1,-1)),(99,(1,-1,0,0,-1,0)),(10,(1,-1,0,0,-1,1)),(-1,(1,-1,1,-1,-1,-1)),(3,(1,-1,1,-1,-1,0)),(1,(1,-1,1,0,-1,-1)),(7,(1,-1,1,0,-1,0)),(22,(1,0,-1,0,-1,0)),(10,(1,0,-1,0,-1,1)),(35,(1,0,-1,0,0,0)),(10,(1,0,-1,0,0,1)),(13,(1,0,-1,1,0,0)),(-6,(1,0,-1,1,0,1)),(13,(1,0,0,-1,-1,-1)),(34,(1,0,0,-1,-1,0)),(35,(1,0,0,0,-1,-1)),(223,(1,0,0,0,-1,0))]
def typedRowShape32_137 : LPoly := [(35,(1,0,0,0,-1,1)),(22,(1,0,0,0,0,-1)),(223,(1,0,0,0,0,0)),(22,(1,0,0,0,0,1)),(34,(1,0,0,1,0,0)),(13,(1,0,0,1,0,1)),(-6,(1,0,1,-1,-1,-1)),(13,(1,0,1,-1,-1,0)),(10,(1,0,1,0,-1,-1)),(22,(1,0,1,0,-1,0)),(10,(1,0,1,0,0,-1)),(35,(1,0,1,0,0,0)),(10,(1,1,-1,0,0,0)),(1,(1,1,-1,0,0,1)),(3,(1,1,-1,1,0,0)),(-1,(1,1,-1,1,0,1)),(7,(1,1,0,0,0,-1)),(99,(1,1,0,0,0,0)),(7,(1,1,0,0,0,1)),(14,(1,1,0,1,0,0))]
def typedRowShape32_138 : LPoly := [(3,(1,1,0,1,0,1)),(1,(1,1,1,0,0,-1)),(10,(1,1,1,0,0,0))]
def SixPartition32R10PLLVal : LPoly := (typedRowShape32_136++(typedRowShape32_137++typedRowShape32_138))

def typedRowShape32_139 : LPoly := [(7,(-1,1,1,0,1,0)),(-3,(0,-1,-1,0,-1,0)),(31,(0,-1,-1,0,0,0)),(10,(0,-1,-1,0,0,1)),(5,(0,-1,-1,1,0,0)),(-2,(0,-1,-1,1,0,1)),(3,(0,-1,0,-1,-1,-1)),(14,(0,-1,0,-1,-1,0)),(5,(0,-1,0,-1,0,-1)),(18,(0,-1,0,-1,0,0)),(-3,(0,-1,0,0,-1,-1)),(-31,(0,-1,0,0,-1,0)),(-3,(0,-1,0,0,-1,1)),(31,(0,-1,0,0,0,-1)),(272,(0,-1,0,0,0,0)),(31,(0,-1,0,0,0,1)),(18,(0,-1,0,1,0,0)),(5,(0,-1,0,1,0,1)),(-1,(0,-1,1,-1,-1,-1)),(3,(0,-1,1,-1,-1,0))]
def typedRowShape32_140 : LPoly := [(-2,(0,-1,1,-1,0,-1))]
def SixPartition32R10PLRLRaw : LPoly := (typedRowShape32_139++typedRowShape32_140)
def typedRowShape32_141 : LPoly := [(-2,(0,1,-1,1,0,1)),(3,(0,1,-1,1,1,0)),(-1,(0,1,-1,1,1,1)),(5,(0,1,0,-1,0,-1)),(18,(0,1,0,-1,0,0)),(31,(0,1,0,0,0,-1)),(272,(0,1,0,0,0,0)),(31,(0,1,0,0,0,1)),(-3,(0,1,0,0,1,-1)),(-31,(0,1,0,0,1,0)),(-3,(0,1,0,0,1,1)),(18,(0,1,0,1,0,0)),(5,(0,1,0,1,0,1)),(14,(0,1,0,1,1,0)),(3,(0,1,0,1,1,1)),(-2,(0,1,1,-1,0,-1)),(5,(0,1,1,-1,0,0)),(10,(0,1,1,0,0,-1)),(31,(0,1,1,0,0,0)),(-3,(0,1,1,0,1,0))]
def typedRowShape32_142 : LPoly := [(7,(1,-1,-1,0,-1,0))]
def SixPartition32R10PLRLVal : LPoly := (typedRowShape32_141++typedRowShape32_142)

def typedRowShape32_143 : LPoly := [(5,(0,-1,1,-1,0,0)),(-3,(0,-1,1,0,-1,0)),(10,(0,-1,1,0,0,-1)),(31,(0,-1,1,0,0,0)),(7,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,-1,1)),(286,(0,0,-1,0,0,0)),(141,(0,0,-1,0,0,1)),(7,(0,0,-1,0,1,0)),(1,(0,0,-1,0,1,1)),(40,(0,0,-1,1,0,0)),(-19,(0,0,-1,1,0,1)),(-4,(0,0,-1,1,1,0)),(2,(0,0,-1,1,1,1)),(-4,(0,0,0,-1,-1,-1)),(-8,(0,0,0,-1,-1,0)),(40,(0,0,0,-1,0,-1)),(96,(0,0,0,-1,0,0)),(7,(0,0,0,0,-1,-1)),(65,(0,0,0,0,-1,0))]
def typedRowShape32_144 : LPoly := [(7,(0,0,0,0,-1,1)),(286,(0,0,0,0,0,-1))]
def SixPartition32R10PLRRRaw : LPoly := (typedRowShape32_143++typedRowShape32_144)
def typedRowShape32_145 : LPoly := [(286,(0,0,0,0,0,1)),(7,(0,0,0,0,1,-1)),(65,(0,0,0,0,1,0)),(7,(0,0,0,0,1,1)),(96,(0,0,0,1,0,0)),(40,(0,0,0,1,0,1)),(-8,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(2,(0,0,1,-1,-1,-1)),(-4,(0,0,1,-1,-1,0)),(-19,(0,0,1,-1,0,-1)),(40,(0,0,1,-1,0,0)),(1,(0,0,1,0,-1,-1)),(7,(0,0,1,0,-1,0)),(141,(0,0,1,0,0,-1)),(286,(0,0,1,0,0,0)),(1,(0,0,1,0,1,-1)),(7,(0,0,1,0,1,0)),(31,(0,1,-1,0,0,0)),(10,(0,1,-1,0,0,1))]
def typedRowShape32_146 : LPoly := [(-3,(0,1,-1,0,1,0)),(5,(0,1,-1,1,0,0))]
def SixPartition32R10PLRRVal : LPoly := (typedRowShape32_145++typedRowShape32_146)

def SixPartition32R10PLRRaw : LPoly := SixPartition32R10PLRLRaw++SixPartition32R10PLRRRaw
def typedRowShape32_147 : LPoly := [(286,(0,0,0,0,0,1)),(7,(0,0,0,0,1,-1)),(65,(0,0,0,0,1,0)),(7,(0,0,0,0,1,1)),(96,(0,0,0,1,0,0)),(40,(0,0,0,1,0,1)),(-8,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(2,(0,0,1,-1,-1,-1)),(-4,(0,0,1,-1,-1,0)),(-19,(0,0,1,-1,0,-1)),(40,(0,0,1,-1,0,0)),(1,(0,0,1,0,-1,-1)),(7,(0,0,1,0,-1,0)),(141,(0,0,1,0,0,-1)),(286,(0,0,1,0,0,0)),(1,(0,0,1,0,1,-1)),(7,(0,0,1,0,1,0)),(31,(0,1,-1,0,0,0)),(10,(0,1,-1,0,0,1))]
def typedRowShape32_148 : LPoly := [(-3,(0,1,-1,0,1,0)),(5,(0,1,-1,1,0,0)),(-2,(0,1,-1,1,0,1)),(3,(0,1,-1,1,1,0)),(-1,(0,1,-1,1,1,1)),(5,(0,1,0,-1,0,-1)),(18,(0,1,0,-1,0,0)),(31,(0,1,0,0,0,-1)),(272,(0,1,0,0,0,0)),(31,(0,1,0,0,0,1)),(-3,(0,1,0,0,1,-1)),(-31,(0,1,0,0,1,0)),(-3,(0,1,0,0,1,1)),(18,(0,1,0,1,0,0)),(5,(0,1,0,1,0,1)),(14,(0,1,0,1,1,0)),(3,(0,1,0,1,1,1)),(-2,(0,1,1,-1,0,-1)),(5,(0,1,1,-1,0,0)),(10,(0,1,1,0,0,-1))]
def typedRowShape32_149 : LPoly := [(31,(0,1,1,0,0,0)),(-3,(0,1,1,0,1,0)),(7,(1,-1,-1,0,-1,0))]
def SixPartition32R10PLRVal : LPoly := (typedRowShape32_147++(typedRowShape32_148++typedRowShape32_149))

def SixPartition32R10PLRaw : LPoly := SixPartition32R10PLLRaw++SixPartition32R10PLRRaw
def typedRowShape32_150 : LPoly := [(286,(0,0,0,0,0,1)),(7,(0,0,0,0,1,-1)),(65,(0,0,0,0,1,0)),(7,(0,0,0,0,1,1)),(96,(0,0,0,1,0,0)),(40,(0,0,0,1,0,1)),(-8,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(2,(0,0,1,-1,-1,-1)),(-4,(0,0,1,-1,-1,0)),(-19,(0,0,1,-1,0,-1)),(40,(0,0,1,-1,0,0)),(1,(0,0,1,0,-1,-1)),(7,(0,0,1,0,-1,0)),(141,(0,0,1,0,0,-1)),(286,(0,0,1,0,0,0)),(1,(0,0,1,0,1,-1)),(7,(0,0,1,0,1,0)),(31,(0,1,-1,0,0,0)),(10,(0,1,-1,0,0,1))]
def typedRowShape32_151 : LPoly := [(-3,(0,1,-1,0,1,0)),(5,(0,1,-1,1,0,0)),(-2,(0,1,-1,1,0,1)),(3,(0,1,-1,1,1,0)),(-1,(0,1,-1,1,1,1)),(5,(0,1,0,-1,0,-1)),(18,(0,1,0,-1,0,0)),(31,(0,1,0,0,0,-1)),(272,(0,1,0,0,0,0)),(31,(0,1,0,0,0,1)),(-3,(0,1,0,0,1,-1)),(-31,(0,1,0,0,1,0)),(-3,(0,1,0,0,1,1)),(18,(0,1,0,1,0,0)),(5,(0,1,0,1,0,1)),(14,(0,1,0,1,1,0)),(3,(0,1,0,1,1,1)),(-2,(0,1,1,-1,0,-1)),(5,(0,1,1,-1,0,0)),(10,(0,1,1,0,0,-1))]
def typedRowShape32_152 : LPoly := [(31,(0,1,1,0,0,0)),(-3,(0,1,1,0,1,0)),(7,(1,-1,-1,0,-1,0)),(1,(1,-1,-1,0,-1,1)),(3,(1,-1,0,-1,-1,-1)),(14,(1,-1,0,-1,-1,0)),(10,(1,-1,0,0,-1,-1)),(99,(1,-1,0,0,-1,0)),(10,(1,-1,0,0,-1,1)),(-1,(1,-1,1,-1,-1,-1)),(3,(1,-1,1,-1,-1,0)),(1,(1,-1,1,0,-1,-1)),(7,(1,-1,1,0,-1,0)),(22,(1,0,-1,0,-1,0)),(10,(1,0,-1,0,-1,1)),(35,(1,0,-1,0,0,0)),(10,(1,0,-1,0,0,1)),(13,(1,0,-1,1,0,0)),(-6,(1,0,-1,1,0,1)),(13,(1,0,0,-1,-1,-1))]
def typedRowShape32_153 : LPoly := [(34,(1,0,0,-1,-1,0)),(35,(1,0,0,0,-1,-1)),(223,(1,0,0,0,-1,0)),(35,(1,0,0,0,-1,1)),(22,(1,0,0,0,0,-1)),(223,(1,0,0,0,0,0)),(22,(1,0,0,0,0,1)),(34,(1,0,0,1,0,0)),(13,(1,0,0,1,0,1)),(-6,(1,0,1,-1,-1,-1)),(13,(1,0,1,-1,-1,0)),(10,(1,0,1,0,-1,-1)),(22,(1,0,1,0,-1,0)),(10,(1,0,1,0,0,-1)),(35,(1,0,1,0,0,0)),(10,(1,1,-1,0,0,0)),(1,(1,1,-1,0,0,1)),(3,(1,1,-1,1,0,0)),(-1,(1,1,-1,1,0,1)),(7,(1,1,0,0,0,-1))]
def typedRowShape32_154 : LPoly := [(99,(1,1,0,0,0,0)),(7,(1,1,0,0,0,1)),(14,(1,1,0,1,0,0)),(3,(1,1,0,1,0,1)),(1,(1,1,1,0,0,-1)),(10,(1,1,1,0,0,0))]
def SixPartition32R10PLVal : LPoly := ((typedRowShape32_150++typedRowShape32_151)++(typedRowShape32_152++(typedRowShape32_153++typedRowShape32_154)))

def typedRowShape32_155 : LPoly := [(1835,(0,0,0,0,0,0)),(286,(0,0,0,0,0,1)),(7,(0,0,0,0,1,-1)),(65,(0,0,0,0,1,0)),(7,(0,0,0,0,1,1)),(96,(0,0,0,1,0,0)),(40,(0,0,0,1,0,1)),(-8,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(2,(0,0,1,-1,-1,-1)),(-4,(0,0,1,-1,-1,0)),(-19,(0,0,1,-1,0,-1)),(40,(0,0,1,-1,0,0)),(1,(0,0,1,0,-1,-1)),(7,(0,0,1,0,-1,0)),(141,(0,0,1,0,0,-1)),(286,(0,0,1,0,0,0)),(1,(0,0,1,0,1,-1)),(7,(0,0,1,0,1,0)),(31,(0,1,-1,0,0,0))]
def typedRowShape32_156 : LPoly := [(10,(0,1,-1,0,0,1))]
def SixPartition32R10PRLLRaw : LPoly := (typedRowShape32_155++typedRowShape32_156)
def SixPartition32R10PRLLVal : LPoly := [(286,(0,0,0,0,0,1)),(7,(0,0,0,0,1,-1)),(65,(0,0,0,0,1,0)),(7,(0,0,0,0,1,1)),(96,(0,0,0,1,0,0)),(40,(0,0,0,1,0,1)),(-8,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(2,(0,0,1,-1,-1,-1)),(-4,(0,0,1,-1,-1,0)),(-19,(0,0,1,-1,0,-1)),(40,(0,0,1,-1,0,0)),(1,(0,0,1,0,-1,-1)),(7,(0,0,1,0,-1,0)),(141,(0,0,1,0,0,-1)),(286,(0,0,1,0,0,0)),(1,(0,0,1,0,1,-1)),(7,(0,0,1,0,1,0)),(31,(0,1,-1,0,0,0)),(10,(0,1,-1,0,0,1))]

def typedRowShape32_157 : LPoly := [(-3,(0,1,-1,0,1,0)),(5,(0,1,-1,1,0,0)),(-2,(0,1,-1,1,0,1)),(3,(0,1,-1,1,1,0)),(-1,(0,1,-1,1,1,1)),(5,(0,1,0,-1,0,-1)),(18,(0,1,0,-1,0,0)),(31,(0,1,0,0,0,-1)),(272,(0,1,0,0,0,0)),(31,(0,1,0,0,0,1)),(-3,(0,1,0,0,1,-1)),(-31,(0,1,0,0,1,0)),(-3,(0,1,0,0,1,1)),(18,(0,1,0,1,0,0)),(5,(0,1,0,1,0,1)),(14,(0,1,0,1,1,0)),(3,(0,1,0,1,1,1)),(-2,(0,1,1,-1,0,-1)),(5,(0,1,1,-1,0,0)),(10,(0,1,1,0,0,-1))]
def typedRowShape32_158 : LPoly := [(31,(0,1,1,0,0,0)),(-3,(0,1,1,0,1,0))]
def SixPartition32R10PRLRRaw : LPoly := (typedRowShape32_157++typedRowShape32_158)
def typedRowShape32_159 : LPoly := [(-3,(0,1,-1,0,1,0)),(5,(0,1,-1,1,0,0)),(-2,(0,1,-1,1,0,1)),(3,(0,1,-1,1,1,0)),(-1,(0,1,-1,1,1,1)),(5,(0,1,0,-1,0,-1)),(18,(0,1,0,-1,0,0)),(31,(0,1,0,0,0,-1)),(272,(0,1,0,0,0,0)),(31,(0,1,0,0,0,1)),(-3,(0,1,0,0,1,-1)),(-31,(0,1,0,0,1,0)),(-3,(0,1,0,0,1,1)),(18,(0,1,0,1,0,0)),(5,(0,1,0,1,0,1)),(14,(0,1,0,1,1,0)),(3,(0,1,0,1,1,1)),(-2,(0,1,1,-1,0,-1)),(5,(0,1,1,-1,0,0)),(10,(0,1,1,0,0,-1))]
def typedRowShape32_160 : LPoly := [(31,(0,1,1,0,0,0)),(-3,(0,1,1,0,1,0))]
def SixPartition32R10PRLRVal : LPoly := (typedRowShape32_159++typedRowShape32_160)

def SixPartition32R10PRLRaw : LPoly := SixPartition32R10PRLLRaw++SixPartition32R10PRLRRaw
def typedRowShape32_161 : LPoly := [(286,(0,0,0,0,0,1)),(7,(0,0,0,0,1,-1)),(65,(0,0,0,0,1,0)),(7,(0,0,0,0,1,1)),(96,(0,0,0,1,0,0)),(40,(0,0,0,1,0,1)),(-8,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(2,(0,0,1,-1,-1,-1)),(-4,(0,0,1,-1,-1,0)),(-19,(0,0,1,-1,0,-1)),(40,(0,0,1,-1,0,0)),(1,(0,0,1,0,-1,-1)),(7,(0,0,1,0,-1,0)),(141,(0,0,1,0,0,-1)),(286,(0,0,1,0,0,0)),(1,(0,0,1,0,1,-1)),(7,(0,0,1,0,1,0)),(31,(0,1,-1,0,0,0)),(10,(0,1,-1,0,0,1))]
def typedRowShape32_162 : LPoly := [(-3,(0,1,-1,0,1,0)),(5,(0,1,-1,1,0,0)),(-2,(0,1,-1,1,0,1)),(3,(0,1,-1,1,1,0)),(-1,(0,1,-1,1,1,1)),(5,(0,1,0,-1,0,-1)),(18,(0,1,0,-1,0,0)),(31,(0,1,0,0,0,-1)),(272,(0,1,0,0,0,0)),(31,(0,1,0,0,0,1)),(-3,(0,1,0,0,1,-1)),(-31,(0,1,0,0,1,0)),(-3,(0,1,0,0,1,1)),(18,(0,1,0,1,0,0)),(5,(0,1,0,1,0,1)),(14,(0,1,0,1,1,0)),(3,(0,1,0,1,1,1)),(-2,(0,1,1,-1,0,-1)),(5,(0,1,1,-1,0,0)),(10,(0,1,1,0,0,-1))]
def typedRowShape32_163 : LPoly := [(31,(0,1,1,0,0,0)),(-3,(0,1,1,0,1,0))]
def SixPartition32R10PRLVal : LPoly := (typedRowShape32_161++(typedRowShape32_162++typedRowShape32_163))

def typedRowShape32_164 : LPoly := [(7,(1,-1,-1,0,-1,0)),(1,(1,-1,-1,0,-1,1)),(3,(1,-1,0,-1,-1,-1)),(14,(1,-1,0,-1,-1,0)),(10,(1,-1,0,0,-1,-1)),(99,(1,-1,0,0,-1,0)),(10,(1,-1,0,0,-1,1)),(-1,(1,-1,1,-1,-1,-1)),(3,(1,-1,1,-1,-1,0)),(1,(1,-1,1,0,-1,-1)),(7,(1,-1,1,0,-1,0)),(22,(1,0,-1,0,-1,0)),(10,(1,0,-1,0,-1,1)),(35,(1,0,-1,0,0,0)),(10,(1,0,-1,0,0,1)),(13,(1,0,-1,1,0,0)),(-6,(1,0,-1,1,0,1)),(13,(1,0,0,-1,-1,-1)),(34,(1,0,0,-1,-1,0)),(35,(1,0,0,0,-1,-1))]
def typedRowShape32_165 : LPoly := [(223,(1,0,0,0,-1,0)),(35,(1,0,0,0,-1,1))]
def SixPartition32R10PRRLRaw : LPoly := (typedRowShape32_164++typedRowShape32_165)
def typedRowShape32_166 : LPoly := [(7,(1,-1,-1,0,-1,0)),(1,(1,-1,-1,0,-1,1)),(3,(1,-1,0,-1,-1,-1)),(14,(1,-1,0,-1,-1,0)),(10,(1,-1,0,0,-1,-1)),(99,(1,-1,0,0,-1,0)),(10,(1,-1,0,0,-1,1)),(-1,(1,-1,1,-1,-1,-1)),(3,(1,-1,1,-1,-1,0)),(1,(1,-1,1,0,-1,-1)),(7,(1,-1,1,0,-1,0)),(22,(1,0,-1,0,-1,0)),(10,(1,0,-1,0,-1,1)),(35,(1,0,-1,0,0,0)),(10,(1,0,-1,0,0,1)),(13,(1,0,-1,1,0,0)),(-6,(1,0,-1,1,0,1)),(13,(1,0,0,-1,-1,-1)),(34,(1,0,0,-1,-1,0)),(35,(1,0,0,0,-1,-1))]
def typedRowShape32_167 : LPoly := [(223,(1,0,0,0,-1,0)),(35,(1,0,0,0,-1,1))]
def SixPartition32R10PRRLVal : LPoly := (typedRowShape32_166++typedRowShape32_167)

def typedRowShape32_168 : LPoly := [(22,(1,0,0,0,0,-1)),(223,(1,0,0,0,0,0)),(22,(1,0,0,0,0,1)),(34,(1,0,0,1,0,0)),(13,(1,0,0,1,0,1)),(-6,(1,0,1,-1,-1,-1)),(13,(1,0,1,-1,-1,0)),(10,(1,0,1,0,-1,-1)),(22,(1,0,1,0,-1,0)),(10,(1,0,1,0,0,-1)),(35,(1,0,1,0,0,0)),(10,(1,1,-1,0,0,0)),(1,(1,1,-1,0,0,1)),(3,(1,1,-1,1,0,0)),(-1,(1,1,-1,1,0,1)),(7,(1,1,0,0,0,-1)),(99,(1,1,0,0,0,0)),(7,(1,1,0,0,0,1)),(14,(1,1,0,1,0,0)),(3,(1,1,0,1,0,1))]
def typedRowShape32_169 : LPoly := [(1,(1,1,1,0,0,-1)),(10,(1,1,1,0,0,0))]
def SixPartition32R10PRRRRaw : LPoly := (typedRowShape32_168++typedRowShape32_169)
def typedRowShape32_170 : LPoly := [(22,(1,0,0,0,0,-1)),(223,(1,0,0,0,0,0)),(22,(1,0,0,0,0,1)),(34,(1,0,0,1,0,0)),(13,(1,0,0,1,0,1)),(-6,(1,0,1,-1,-1,-1)),(13,(1,0,1,-1,-1,0)),(10,(1,0,1,0,-1,-1)),(22,(1,0,1,0,-1,0)),(10,(1,0,1,0,0,-1)),(35,(1,0,1,0,0,0)),(10,(1,1,-1,0,0,0)),(1,(1,1,-1,0,0,1)),(3,(1,1,-1,1,0,0)),(-1,(1,1,-1,1,0,1)),(7,(1,1,0,0,0,-1)),(99,(1,1,0,0,0,0)),(7,(1,1,0,0,0,1)),(14,(1,1,0,1,0,0)),(3,(1,1,0,1,0,1))]
def typedRowShape32_171 : LPoly := [(1,(1,1,1,0,0,-1)),(10,(1,1,1,0,0,0))]
def SixPartition32R10PRRRVal : LPoly := (typedRowShape32_170++typedRowShape32_171)

def SixPartition32R10PRRRaw : LPoly := SixPartition32R10PRRLRaw++SixPartition32R10PRRRRaw
def typedRowShape32_172 : LPoly := [(7,(1,-1,-1,0,-1,0)),(1,(1,-1,-1,0,-1,1)),(3,(1,-1,0,-1,-1,-1)),(14,(1,-1,0,-1,-1,0)),(10,(1,-1,0,0,-1,-1)),(99,(1,-1,0,0,-1,0)),(10,(1,-1,0,0,-1,1)),(-1,(1,-1,1,-1,-1,-1)),(3,(1,-1,1,-1,-1,0)),(1,(1,-1,1,0,-1,-1)),(7,(1,-1,1,0,-1,0)),(22,(1,0,-1,0,-1,0)),(10,(1,0,-1,0,-1,1)),(35,(1,0,-1,0,0,0)),(10,(1,0,-1,0,0,1)),(13,(1,0,-1,1,0,0)),(-6,(1,0,-1,1,0,1)),(13,(1,0,0,-1,-1,-1)),(34,(1,0,0,-1,-1,0)),(35,(1,0,0,0,-1,-1))]
def typedRowShape32_173 : LPoly := [(223,(1,0,0,0,-1,0)),(35,(1,0,0,0,-1,1)),(22,(1,0,0,0,0,-1)),(223,(1,0,0,0,0,0)),(22,(1,0,0,0,0,1)),(34,(1,0,0,1,0,0)),(13,(1,0,0,1,0,1)),(-6,(1,0,1,-1,-1,-1)),(13,(1,0,1,-1,-1,0)),(10,(1,0,1,0,-1,-1)),(22,(1,0,1,0,-1,0)),(10,(1,0,1,0,0,-1)),(35,(1,0,1,0,0,0)),(10,(1,1,-1,0,0,0)),(1,(1,1,-1,0,0,1)),(3,(1,1,-1,1,0,0)),(-1,(1,1,-1,1,0,1)),(7,(1,1,0,0,0,-1)),(99,(1,1,0,0,0,0)),(7,(1,1,0,0,0,1))]
def typedRowShape32_174 : LPoly := [(14,(1,1,0,1,0,0)),(3,(1,1,0,1,0,1)),(1,(1,1,1,0,0,-1)),(10,(1,1,1,0,0,0))]
def SixPartition32R10PRRVal : LPoly := (typedRowShape32_172++(typedRowShape32_173++typedRowShape32_174))

def SixPartition32R10PRRaw : LPoly := SixPartition32R10PRLRaw++SixPartition32R10PRRRaw
def typedRowShape32_175 : LPoly := [(286,(0,0,0,0,0,1)),(7,(0,0,0,0,1,-1)),(65,(0,0,0,0,1,0)),(7,(0,0,0,0,1,1)),(96,(0,0,0,1,0,0)),(40,(0,0,0,1,0,1)),(-8,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(2,(0,0,1,-1,-1,-1)),(-4,(0,0,1,-1,-1,0)),(-19,(0,0,1,-1,0,-1)),(40,(0,0,1,-1,0,0)),(1,(0,0,1,0,-1,-1)),(7,(0,0,1,0,-1,0)),(141,(0,0,1,0,0,-1)),(286,(0,0,1,0,0,0)),(1,(0,0,1,0,1,-1)),(7,(0,0,1,0,1,0)),(31,(0,1,-1,0,0,0)),(10,(0,1,-1,0,0,1))]
def typedRowShape32_176 : LPoly := [(-3,(0,1,-1,0,1,0)),(5,(0,1,-1,1,0,0)),(-2,(0,1,-1,1,0,1)),(3,(0,1,-1,1,1,0)),(-1,(0,1,-1,1,1,1)),(5,(0,1,0,-1,0,-1)),(18,(0,1,0,-1,0,0)),(31,(0,1,0,0,0,-1)),(272,(0,1,0,0,0,0)),(31,(0,1,0,0,0,1)),(-3,(0,1,0,0,1,-1)),(-31,(0,1,0,0,1,0)),(-3,(0,1,0,0,1,1)),(18,(0,1,0,1,0,0)),(5,(0,1,0,1,0,1)),(14,(0,1,0,1,1,0)),(3,(0,1,0,1,1,1)),(-2,(0,1,1,-1,0,-1)),(5,(0,1,1,-1,0,0)),(10,(0,1,1,0,0,-1))]
def typedRowShape32_177 : LPoly := [(31,(0,1,1,0,0,0)),(-3,(0,1,1,0,1,0)),(7,(1,-1,-1,0,-1,0)),(1,(1,-1,-1,0,-1,1)),(3,(1,-1,0,-1,-1,-1)),(14,(1,-1,0,-1,-1,0)),(10,(1,-1,0,0,-1,-1)),(99,(1,-1,0,0,-1,0)),(10,(1,-1,0,0,-1,1)),(-1,(1,-1,1,-1,-1,-1)),(3,(1,-1,1,-1,-1,0)),(1,(1,-1,1,0,-1,-1)),(7,(1,-1,1,0,-1,0)),(22,(1,0,-1,0,-1,0)),(10,(1,0,-1,0,-1,1)),(35,(1,0,-1,0,0,0)),(10,(1,0,-1,0,0,1)),(13,(1,0,-1,1,0,0)),(-6,(1,0,-1,1,0,1)),(13,(1,0,0,-1,-1,-1))]
def typedRowShape32_178 : LPoly := [(34,(1,0,0,-1,-1,0)),(35,(1,0,0,0,-1,-1)),(223,(1,0,0,0,-1,0)),(35,(1,0,0,0,-1,1)),(22,(1,0,0,0,0,-1)),(223,(1,0,0,0,0,0)),(22,(1,0,0,0,0,1)),(34,(1,0,0,1,0,0)),(13,(1,0,0,1,0,1)),(-6,(1,0,1,-1,-1,-1)),(13,(1,0,1,-1,-1,0)),(10,(1,0,1,0,-1,-1)),(22,(1,0,1,0,-1,0)),(10,(1,0,1,0,0,-1)),(35,(1,0,1,0,0,0)),(10,(1,1,-1,0,0,0)),(1,(1,1,-1,0,0,1)),(3,(1,1,-1,1,0,0)),(-1,(1,1,-1,1,0,1)),(7,(1,1,0,0,0,-1))]
def typedRowShape32_179 : LPoly := [(99,(1,1,0,0,0,0)),(7,(1,1,0,0,0,1)),(14,(1,1,0,1,0,0)),(3,(1,1,0,1,0,1)),(1,(1,1,1,0,0,-1)),(10,(1,1,1,0,0,0))]
def SixPartition32R10PRVal : LPoly := ((typedRowShape32_175++typedRowShape32_176)++(typedRowShape32_177++(typedRowShape32_178++typedRowShape32_179)))

def SixPartition32R10PRaw : LPoly := SixPartition32R10PLRaw++SixPartition32R10PRRaw
def typedRowShape32_180 : LPoly := [(572,(0,0,0,0,0,1)),(14,(0,0,0,0,1,-1)),(130,(0,0,0,0,1,0)),(14,(0,0,0,0,1,1)),(192,(0,0,0,1,0,0)),(80,(0,0,0,1,0,1)),(-16,(0,0,0,1,1,0)),(-8,(0,0,0,1,1,1)),(4,(0,0,1,-1,-1,-1)),(-8,(0,0,1,-1,-1,0)),(-38,(0,0,1,-1,0,-1)),(80,(0,0,1,-1,0,0)),(2,(0,0,1,0,-1,-1)),(14,(0,0,1,0,-1,0)),(282,(0,0,1,0,0,-1)),(572,(0,0,1,0,0,0)),(2,(0,0,1,0,1,-1)),(14,(0,0,1,0,1,0)),(62,(0,1,-1,0,0,0)),(20,(0,1,-1,0,0,1))]
def typedRowShape32_181 : LPoly := [(-6,(0,1,-1,0,1,0)),(10,(0,1,-1,1,0,0)),(-4,(0,1,-1,1,0,1)),(6,(0,1,-1,1,1,0)),(-2,(0,1,-1,1,1,1)),(10,(0,1,0,-1,0,-1)),(36,(0,1,0,-1,0,0)),(62,(0,1,0,0,0,-1)),(544,(0,1,0,0,0,0)),(62,(0,1,0,0,0,1)),(-6,(0,1,0,0,1,-1)),(-62,(0,1,0,0,1,0)),(-6,(0,1,0,0,1,1)),(36,(0,1,0,1,0,0)),(10,(0,1,0,1,0,1)),(28,(0,1,0,1,1,0)),(6,(0,1,0,1,1,1)),(-4,(0,1,1,-1,0,-1)),(10,(0,1,1,-1,0,0)),(20,(0,1,1,0,0,-1))]
def typedRowShape32_182 : LPoly := [(62,(0,1,1,0,0,0)),(-6,(0,1,1,0,1,0)),(14,(1,-1,-1,0,-1,0)),(2,(1,-1,-1,0,-1,1)),(6,(1,-1,0,-1,-1,-1)),(28,(1,-1,0,-1,-1,0)),(20,(1,-1,0,0,-1,-1)),(198,(1,-1,0,0,-1,0)),(20,(1,-1,0,0,-1,1)),(-2,(1,-1,1,-1,-1,-1)),(6,(1,-1,1,-1,-1,0)),(2,(1,-1,1,0,-1,-1)),(14,(1,-1,1,0,-1,0)),(44,(1,0,-1,0,-1,0)),(20,(1,0,-1,0,-1,1)),(70,(1,0,-1,0,0,0)),(20,(1,0,-1,0,0,1)),(26,(1,0,-1,1,0,0)),(-12,(1,0,-1,1,0,1)),(26,(1,0,0,-1,-1,-1))]
def typedRowShape32_183 : LPoly := [(68,(1,0,0,-1,-1,0)),(70,(1,0,0,0,-1,-1)),(446,(1,0,0,0,-1,0)),(70,(1,0,0,0,-1,1)),(44,(1,0,0,0,0,-1)),(446,(1,0,0,0,0,0)),(44,(1,0,0,0,0,1)),(68,(1,0,0,1,0,0)),(26,(1,0,0,1,0,1)),(-12,(1,0,1,-1,-1,-1)),(26,(1,0,1,-1,-1,0)),(20,(1,0,1,0,-1,-1)),(44,(1,0,1,0,-1,0)),(20,(1,0,1,0,0,-1)),(70,(1,0,1,0,0,0)),(20,(1,1,-1,0,0,0)),(2,(1,1,-1,0,0,1)),(6,(1,1,-1,1,0,0)),(-2,(1,1,-1,1,0,1)),(14,(1,1,0,0,0,-1))]
def typedRowShape32_184 : LPoly := [(198,(1,1,0,0,0,0)),(14,(1,1,0,0,0,1)),(28,(1,1,0,1,0,0)),(6,(1,1,0,1,0,1)),(2,(1,1,1,0,0,-1)),(20,(1,1,1,0,0,0))]
def SixPartition32R10PVal : LPoly := ((typedRowShape32_180++typedRowShape32_181)++(typedRowShape32_182++(typedRowShape32_183++typedRowShape32_184)))

def typedRowShape32_185 : LPoly := [(76,(0,0,0,-1,0,0)),(76,(0,0,1,0,0,-1)),(-38,(0,0,1,-1,0,-1)),(24,(1,0,0,-1,-1,0)),(24,(0,0,1,0,0,-1)),(-12,(1,0,1,-1,-1,-1)),(8,(0,0,-1,0,0,1)),(8,(0,-1,0,1,0,0)),(-4,(0,-1,-1,1,0,1)),(8,(0,0,1,0,0,-1)),(8,(0,-1,0,-1,0,0)),(-4,(0,-1,1,-1,0,-1)),(4,(0,0,1,0,0,-1)),(4,(1,-1,0,-1,-1,0)),(-2,(1,-1,1,-1,-1,-1)),(32,(1,0,0,0,-1,0)),(32,(-1,0,0,-1,0,0)),(-16,(0,0,0,-1,-1,0)),(16,(1,0,0,0,-1,-1)),(16,(-1,0,0,-1,0,0))]
def typedRowShape32_186 : LPoly := [(-8,(0,0,0,-1,-1,-1)),(4,(0,0,0,0,0,-1)),(4,(-1,0,1,-1,0,0)),(-2,(-1,0,1,-1,0,-1)),(20,(0,0,0,-1,0,0)),(20,(-1,0,1,0,0,-1)),(-10,(-1,0,1,-1,0,-1)),(16,(1,0,0,-1,-1,0)),(16,(-1,0,1,0,0,0)),(-8,(0,0,1,-1,-1,0))]
def SixPartition32R10QLLRaw : LPoly := (typedRowShape32_185++typedRowShape32_186)
def typedRowShape32_187 : LPoly := [(4,(0,0,0,0,0,1)),(96,(0,0,0,1,0,0)),(-16,(0,0,0,1,1,0)),(-8,(0,0,0,1,1,1)),(-8,(0,0,1,-1,-1,0)),(-38,(0,0,1,-1,0,-1)),(120,(0,0,1,0,0,-1)),(-4,(0,1,-1,1,0,1)),(8,(0,1,0,-1,0,0)),(8,(0,1,0,1,0,0)),(-4,(0,1,1,-1,0,-1)),(4,(1,-1,0,-1,-1,0)),(-2,(1,-1,1,-1,-1,-1)),(16,(1,0,-1,0,0,0)),(20,(1,0,-1,0,0,1)),(4,(1,0,-1,1,0,0)),(-12,(1,0,-1,1,0,1)),(40,(1,0,0,-1,-1,0)),(16,(1,0,0,0,-1,-1)),(32,(1,0,0,0,-1,0))]
def typedRowShape32_188 : LPoly := [(48,(1,0,0,1,0,0)),(-12,(1,0,1,-1,-1,-1))]
def SixPartition32R10QLLVal : LPoly := (typedRowShape32_187++typedRowShape32_188)

def typedRowShape32_189 : LPoly := [(12,(1,-1,0,0,-1,0)),(12,(-1,0,-1,0,0,0)),(-6,(0,-1,-1,0,-1,0)),(12,(1,0,0,0,-1,1)),(12,(-1,-1,0,0,0,0)),(-6,(0,-1,0,0,-1,1)),(124,(1,-1,0,0,-1,0)),(124,(-1,0,0,0,0,0)),(-62,(0,-1,0,0,-1,0)),(12,(1,0,0,0,-1,-1)),(12,(-1,-1,0,0,0,0)),(-6,(0,-1,0,0,-1,-1)),(12,(1,-1,0,0,-1,0)),(12,(-1,0,1,0,0,0)),(-6,(0,-1,1,0,-1,0)),(4,(0,0,1,0,0,-1)),(4,(-1,-1,0,-1,0,0)),(-2,(-1,-1,1,-1,0,-1)),(4,(1,0,1,0,-1,-1)),(4,(-1,-1,0,-1,0,0))]
def typedRowShape32_190 : LPoly := [(-2,(0,-1,1,-1,-1,-1)),(568,(0,0,0,0,0,-1)),(58,(1,0,0,0,-1,1)),(414,(1,0,0,0,-1,0)),(42,(1,0,0,0,-1,-1)),(96,(0,0,0,-1,0,0)),(80,(0,0,0,-1,0,-1)),(28,(1,0,0,-1,-1,0)),(26,(1,0,0,-1,-1,-1)),(44,(-1,0,1,0,1,0))]
def SixPartition32R10QLRRaw : LPoly := (typedRowShape32_189++typedRowShape32_190)
def typedRowShape32_191 : LPoly := [(568,(0,0,0,0,0,1)),(96,(0,0,0,1,0,0)),(80,(0,0,0,1,0,1)),(4,(0,0,1,0,0,-1)),(-6,(0,1,-1,0,1,0)),(-2,(0,1,-1,1,1,1)),(-6,(0,1,0,0,1,-1)),(-62,(0,1,0,0,1,0)),(-6,(0,1,0,0,1,1)),(-6,(0,1,1,0,1,0)),(148,(1,-1,0,0,-1,0)),(44,(1,0,-1,0,-1,0)),(12,(1,0,-1,0,0,0)),(26,(1,0,0,-1,-1,-1)),(28,(1,0,0,-1,-1,0)),(54,(1,0,0,0,-1,-1)),(414,(1,0,0,0,-1,0)),(70,(1,0,0,0,-1,1)),(124,(1,0,0,0,0,0)),(4,(1,0,1,0,-1,-1))]
def typedRowShape32_192 : LPoly := [(12,(1,0,1,0,0,0)),(-2,(1,1,-1,1,0,1)),(24,(1,1,0,0,0,0)),(8,(1,1,0,1,0,0))]
def SixPartition32R10QLRVal : LPoly := (typedRowShape32_191++typedRowShape32_192)

def SixPartition32R10QLRaw : LPoly := SixPartition32R10QLLRaw++SixPartition32R10QLRRaw
def typedRowShape32_193 : LPoly := [(572,(0,0,0,0,0,1)),(192,(0,0,0,1,0,0)),(80,(0,0,0,1,0,1)),(-16,(0,0,0,1,1,0)),(-8,(0,0,0,1,1,1)),(-8,(0,0,1,-1,-1,0)),(-38,(0,0,1,-1,0,-1)),(124,(0,0,1,0,0,-1)),(-6,(0,1,-1,0,1,0)),(-4,(0,1,-1,1,0,1)),(-2,(0,1,-1,1,1,1)),(8,(0,1,0,-1,0,0)),(-6,(0,1,0,0,1,-1)),(-62,(0,1,0,0,1,0)),(-6,(0,1,0,0,1,1)),(8,(0,1,0,1,0,0)),(-4,(0,1,1,-1,0,-1)),(-6,(0,1,1,0,1,0)),(4,(1,-1,0,-1,-1,0)),(148,(1,-1,0,0,-1,0))]
def typedRowShape32_194 : LPoly := [(-2,(1,-1,1,-1,-1,-1)),(44,(1,0,-1,0,-1,0)),(28,(1,0,-1,0,0,0)),(20,(1,0,-1,0,0,1)),(4,(1,0,-1,1,0,0)),(-12,(1,0,-1,1,0,1)),(26,(1,0,0,-1,-1,-1)),(68,(1,0,0,-1,-1,0)),(70,(1,0,0,0,-1,-1)),(446,(1,0,0,0,-1,0)),(70,(1,0,0,0,-1,1)),(124,(1,0,0,0,0,0)),(48,(1,0,0,1,0,0)),(-12,(1,0,1,-1,-1,-1)),(4,(1,0,1,0,-1,-1)),(12,(1,0,1,0,0,0)),(-2,(1,1,-1,1,0,1)),(24,(1,1,0,0,0,0)),(8,(1,1,0,1,0,0))]
def SixPartition32R10QLVal : LPoly := (typedRowShape32_193++typedRowShape32_194)

def typedRowShape32_195 : LPoly := [(20,(-1,0,1,0,1,-1)),(572,(0,0,1,0,0,0)),(158,(0,0,1,0,0,-1)),(44,(1,0,1,0,-1,0)),(16,(1,0,1,0,-1,-1)),(80,(0,0,1,-1,0,0)),(26,(1,0,1,-1,-1,0)),(10,(0,-1,-1,1,0,0)),(20,(0,-1,-1,0,0,1)),(62,(0,-1,-1,0,0,0)),(2,(1,-1,-1,0,-1,1)),(14,(1,-1,-1,0,-1,0)),(10,(0,-1,0,1,0,1)),(28,(0,-1,0,1,0,0)),(62,(0,-1,0,0,0,1)),(544,(0,-1,0,0,0,0)),(62,(0,-1,0,0,0,-1)),(20,(1,-1,0,0,-1,1)),(50,(1,-1,0,0,-1,0)),(20,(1,-1,0,0,-1,-1))]
def typedRowShape32_196 : LPoly := [(28,(0,-1,0,-1,0,0)),(10,(0,-1,0,-1,0,-1)),(24,(1,-1,0,-1,-1,0)),(6,(1,-1,0,-1,-1,-1)),(62,(0,-1,1,0,0,0)),(20,(0,-1,1,0,0,-1)),(14,(1,-1,1,0,-1,0)),(2,(1,-1,1,0,-1,-1)),(10,(0,-1,1,-1,0,0)),(6,(1,-1,1,-1,-1,0))]
def SixPartition32R10QRLRaw : LPoly := (typedRowShape32_195++typedRowShape32_196)
def typedRowShape32_197 : LPoly := [(80,(0,0,1,-1,0,0)),(158,(0,0,1,0,0,-1)),(572,(0,0,1,0,0,0)),(62,(0,1,-1,0,0,0)),(20,(0,1,-1,0,0,1)),(10,(0,1,-1,1,0,0)),(10,(0,1,0,-1,0,-1)),(28,(0,1,0,-1,0,0)),(62,(0,1,0,0,0,-1)),(544,(0,1,0,0,0,0)),(62,(0,1,0,0,0,1)),(28,(0,1,0,1,0,0)),(10,(0,1,0,1,0,1)),(10,(0,1,1,-1,0,0)),(20,(0,1,1,0,0,-1)),(62,(0,1,1,0,0,0)),(14,(1,-1,-1,0,-1,0)),(2,(1,-1,-1,0,-1,1)),(6,(1,-1,0,-1,-1,-1)),(24,(1,-1,0,-1,-1,0))]
def typedRowShape32_198 : LPoly := [(20,(1,-1,0,0,-1,-1)),(50,(1,-1,0,0,-1,0)),(20,(1,-1,0,0,-1,1)),(6,(1,-1,1,-1,-1,0)),(2,(1,-1,1,0,-1,-1)),(14,(1,-1,1,0,-1,0)),(20,(1,0,-1,0,-1,1)),(26,(1,0,1,-1,-1,0)),(16,(1,0,1,0,-1,-1)),(44,(1,0,1,0,-1,0))]
def SixPartition32R10QRLVal : LPoly := (typedRowShape32_197++typedRowShape32_198)

def typedRowShape32_199 : LPoly := [(20,(-1,0,-1,0,0,1)),(58,(-1,0,-1,0,0,0)),(2,(0,0,-1,0,-1,1)),(14,(0,0,-1,0,-1,0)),(44,(-1,0,0,0,0,1)),(322,(-1,0,0,0,0,0)),(44,(-1,0,0,0,0,-1)),(14,(0,0,0,0,-1,1)),(130,(0,0,0,0,-1,0)),(14,(0,0,0,0,-1,-1)),(20,(-1,0,0,-1,0,0)),(26,(-1,0,0,-1,0,-1)),(42,(-1,0,1,0,0,0)),(14,(0,0,1,0,-1,0)),(2,(0,0,1,0,-1,-1)),(22,(-1,0,1,-1,0,0)),(4,(0,0,1,-1,-1,-1)),(2,(-1,-1,-1,0,0,1)),(20,(-1,-1,-1,0,0,0)),(14,(-1,-1,0,0,0,1))]
def typedRowShape32_200 : LPoly := [(174,(-1,-1,0,0,0,0)),(14,(-1,-1,0,0,0,-1)),(20,(-1,-1,0,-1,0,0)),(6,(-1,-1,0,-1,0,-1)),(28,(0,-1,0,-1,-1,0)),(6,(0,-1,0,-1,-1,-1)),(20,(-1,-1,1,0,0,0)),(2,(-1,-1,1,0,0,-1)),(6,(-1,-1,1,-1,0,0)),(6,(0,-1,1,-1,-1,0))]
def SixPartition32R10QRRRaw : LPoly := (typedRowShape32_199++typedRowShape32_200)
def typedRowShape32_201 : LPoly := [(14,(0,0,0,0,1,-1)),(130,(0,0,0,0,1,0)),(14,(0,0,0,0,1,1)),(4,(0,0,1,-1,-1,-1)),(2,(0,0,1,0,-1,-1)),(14,(0,0,1,0,-1,0)),(2,(0,0,1,0,1,-1)),(14,(0,0,1,0,1,0)),(6,(0,1,-1,1,1,0)),(28,(0,1,0,1,1,0)),(6,(0,1,0,1,1,1)),(42,(1,0,-1,0,0,0)),(22,(1,0,-1,1,0,0)),(44,(1,0,0,0,0,-1)),(322,(1,0,0,0,0,0)),(44,(1,0,0,0,0,1)),(20,(1,0,0,1,0,0)),(26,(1,0,0,1,0,1)),(20,(1,0,1,0,0,-1)),(58,(1,0,1,0,0,0))]
def typedRowShape32_202 : LPoly := [(20,(1,1,-1,0,0,0)),(2,(1,1,-1,0,0,1)),(6,(1,1,-1,1,0,0)),(14,(1,1,0,0,0,-1)),(174,(1,1,0,0,0,0)),(14,(1,1,0,0,0,1)),(20,(1,1,0,1,0,0)),(6,(1,1,0,1,0,1)),(2,(1,1,1,0,0,-1)),(20,(1,1,1,0,0,0))]
def SixPartition32R10QRRVal : LPoly := (typedRowShape32_201++typedRowShape32_202)

def SixPartition32R10QRRaw : LPoly := SixPartition32R10QRLRaw++SixPartition32R10QRRRaw
def typedRowShape32_203 : LPoly := [(14,(0,0,0,0,1,-1)),(130,(0,0,0,0,1,0)),(14,(0,0,0,0,1,1)),(4,(0,0,1,-1,-1,-1)),(80,(0,0,1,-1,0,0)),(2,(0,0,1,0,-1,-1)),(14,(0,0,1,0,-1,0)),(158,(0,0,1,0,0,-1)),(572,(0,0,1,0,0,0)),(2,(0,0,1,0,1,-1)),(14,(0,0,1,0,1,0)),(62,(0,1,-1,0,0,0)),(20,(0,1,-1,0,0,1)),(10,(0,1,-1,1,0,0)),(6,(0,1,-1,1,1,0)),(10,(0,1,0,-1,0,-1)),(28,(0,1,0,-1,0,0)),(62,(0,1,0,0,0,-1)),(544,(0,1,0,0,0,0)),(62,(0,1,0,0,0,1))]
def typedRowShape32_204 : LPoly := [(28,(0,1,0,1,0,0)),(10,(0,1,0,1,0,1)),(28,(0,1,0,1,1,0)),(6,(0,1,0,1,1,1)),(10,(0,1,1,-1,0,0)),(20,(0,1,1,0,0,-1)),(62,(0,1,1,0,0,0)),(14,(1,-1,-1,0,-1,0)),(2,(1,-1,-1,0,-1,1)),(6,(1,-1,0,-1,-1,-1)),(24,(1,-1,0,-1,-1,0)),(20,(1,-1,0,0,-1,-1)),(50,(1,-1,0,0,-1,0)),(20,(1,-1,0,0,-1,1)),(6,(1,-1,1,-1,-1,0)),(2,(1,-1,1,0,-1,-1)),(14,(1,-1,1,0,-1,0)),(20,(1,0,-1,0,-1,1)),(42,(1,0,-1,0,0,0)),(22,(1,0,-1,1,0,0))]
def typedRowShape32_205 : LPoly := [(44,(1,0,0,0,0,-1)),(322,(1,0,0,0,0,0)),(44,(1,0,0,0,0,1)),(20,(1,0,0,1,0,0)),(26,(1,0,0,1,0,1)),(26,(1,0,1,-1,-1,0)),(16,(1,0,1,0,-1,-1)),(44,(1,0,1,0,-1,0)),(20,(1,0,1,0,0,-1)),(58,(1,0,1,0,0,0)),(20,(1,1,-1,0,0,0)),(2,(1,1,-1,0,0,1)),(6,(1,1,-1,1,0,0)),(14,(1,1,0,0,0,-1)),(174,(1,1,0,0,0,0)),(14,(1,1,0,0,0,1)),(20,(1,1,0,1,0,0)),(6,(1,1,0,1,0,1)),(2,(1,1,1,0,0,-1)),(20,(1,1,1,0,0,0))]
def SixPartition32R10QRVal : LPoly := (typedRowShape32_203++(typedRowShape32_204++typedRowShape32_205))

def SixPartition32R10QRaw : LPoly := SixPartition32R10QLRaw++SixPartition32R10QRRaw
def typedRowShape32_206 : LPoly := [(572,(0,0,0,0,0,1)),(14,(0,0,0,0,1,-1)),(130,(0,0,0,0,1,0)),(14,(0,0,0,0,1,1)),(192,(0,0,0,1,0,0)),(80,(0,0,0,1,0,1)),(-16,(0,0,0,1,1,0)),(-8,(0,0,0,1,1,1)),(4,(0,0,1,-1,-1,-1)),(-8,(0,0,1,-1,-1,0)),(-38,(0,0,1,-1,0,-1)),(80,(0,0,1,-1,0,0)),(2,(0,0,1,0,-1,-1)),(14,(0,0,1,0,-1,0)),(282,(0,0,1,0,0,-1)),(572,(0,0,1,0,0,0)),(2,(0,0,1,0,1,-1)),(14,(0,0,1,0,1,0)),(62,(0,1,-1,0,0,0)),(20,(0,1,-1,0,0,1))]
def typedRowShape32_207 : LPoly := [(-6,(0,1,-1,0,1,0)),(10,(0,1,-1,1,0,0)),(-4,(0,1,-1,1,0,1)),(6,(0,1,-1,1,1,0)),(-2,(0,1,-1,1,1,1)),(10,(0,1,0,-1,0,-1)),(36,(0,1,0,-1,0,0)),(62,(0,1,0,0,0,-1)),(544,(0,1,0,0,0,0)),(62,(0,1,0,0,0,1)),(-6,(0,1,0,0,1,-1)),(-62,(0,1,0,0,1,0)),(-6,(0,1,0,0,1,1)),(36,(0,1,0,1,0,0)),(10,(0,1,0,1,0,1)),(28,(0,1,0,1,1,0)),(6,(0,1,0,1,1,1)),(-4,(0,1,1,-1,0,-1)),(10,(0,1,1,-1,0,0)),(20,(0,1,1,0,0,-1))]
def typedRowShape32_208 : LPoly := [(62,(0,1,1,0,0,0)),(-6,(0,1,1,0,1,0)),(14,(1,-1,-1,0,-1,0)),(2,(1,-1,-1,0,-1,1)),(6,(1,-1,0,-1,-1,-1)),(28,(1,-1,0,-1,-1,0)),(20,(1,-1,0,0,-1,-1)),(198,(1,-1,0,0,-1,0)),(20,(1,-1,0,0,-1,1)),(-2,(1,-1,1,-1,-1,-1)),(6,(1,-1,1,-1,-1,0)),(2,(1,-1,1,0,-1,-1)),(14,(1,-1,1,0,-1,0)),(44,(1,0,-1,0,-1,0)),(20,(1,0,-1,0,-1,1)),(70,(1,0,-1,0,0,0)),(20,(1,0,-1,0,0,1)),(26,(1,0,-1,1,0,0)),(-12,(1,0,-1,1,0,1)),(26,(1,0,0,-1,-1,-1))]
def typedRowShape32_209 : LPoly := [(68,(1,0,0,-1,-1,0)),(70,(1,0,0,0,-1,-1)),(446,(1,0,0,0,-1,0)),(70,(1,0,0,0,-1,1)),(44,(1,0,0,0,0,-1)),(446,(1,0,0,0,0,0)),(44,(1,0,0,0,0,1)),(68,(1,0,0,1,0,0)),(26,(1,0,0,1,0,1)),(-12,(1,0,1,-1,-1,-1)),(26,(1,0,1,-1,-1,0)),(20,(1,0,1,0,-1,-1)),(44,(1,0,1,0,-1,0)),(20,(1,0,1,0,0,-1)),(70,(1,0,1,0,0,0)),(20,(1,1,-1,0,0,0)),(2,(1,1,-1,0,0,1)),(6,(1,1,-1,1,0,0)),(-2,(1,1,-1,1,0,1)),(14,(1,1,0,0,0,-1))]
def typedRowShape32_210 : LPoly := [(198,(1,1,0,0,0,0)),(14,(1,1,0,0,0,1)),(28,(1,1,0,1,0,0)),(6,(1,1,0,1,0,1)),(2,(1,1,1,0,0,-1)),(20,(1,1,1,0,0,0))]
def SixPartition32R10QVal : LPoly := ((typedRowShape32_206++typedRowShape32_207)++(typedRowShape32_208++(typedRowShape32_209++typedRowShape32_210)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R10PLLLEq : normGapFuel 170 SixPartition32R10PLLLRaw = SixPartition32R10PLLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R10PLLREq : normGapFuel 170 SixPartition32R10PLLRRaw = SixPartition32R10PLLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R10PLLEq : normGapFuel 171 SixPartition32R10PLLRaw = SixPartition32R10PLLVal := by
  change addLP (normGapFuel 170 SixPartition32R10PLLLRaw) (normGapFuel 170 SixPartition32R10PLLRRaw) = SixPartition32R10PLLVal
  rw [SixPartition32R10PLLLEq,SixPartition32R10PLLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R10PLRLEq : normGapFuel 170 SixPartition32R10PLRLRaw = SixPartition32R10PLRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R10PLRREq : normGapFuel 170 SixPartition32R10PLRRRaw = SixPartition32R10PLRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R10PLREq : normGapFuel 171 SixPartition32R10PLRRaw = SixPartition32R10PLRVal := by
  change addLP (normGapFuel 170 SixPartition32R10PLRLRaw) (normGapFuel 170 SixPartition32R10PLRRRaw) = SixPartition32R10PLRVal
  rw [SixPartition32R10PLRLEq,SixPartition32R10PLRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R10PLEq : normGapFuel 172 SixPartition32R10PLRaw = SixPartition32R10PLVal := by
  change addLP (normGapFuel 171 SixPartition32R10PLLRaw) (normGapFuel 171 SixPartition32R10PLRRaw) = SixPartition32R10PLVal
  rw [SixPartition32R10PLLEq,SixPartition32R10PLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R10PRLLEq : normGapFuel 170 SixPartition32R10PRLLRaw = SixPartition32R10PRLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R10PRLREq : normGapFuel 170 SixPartition32R10PRLRRaw = SixPartition32R10PRLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R10PRLEq : normGapFuel 171 SixPartition32R10PRLRaw = SixPartition32R10PRLVal := by
  change addLP (normGapFuel 170 SixPartition32R10PRLLRaw) (normGapFuel 170 SixPartition32R10PRLRRaw) = SixPartition32R10PRLVal
  rw [SixPartition32R10PRLLEq,SixPartition32R10PRLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R10PRRLEq : normGapFuel 170 SixPartition32R10PRRLRaw = SixPartition32R10PRRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R10PRRREq : normGapFuel 170 SixPartition32R10PRRRRaw = SixPartition32R10PRRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R10PRREq : normGapFuel 171 SixPartition32R10PRRRaw = SixPartition32R10PRRVal := by
  change addLP (normGapFuel 170 SixPartition32R10PRRLRaw) (normGapFuel 170 SixPartition32R10PRRRRaw) = SixPartition32R10PRRVal
  rw [SixPartition32R10PRRLEq,SixPartition32R10PRRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R10PREq : normGapFuel 172 SixPartition32R10PRRaw = SixPartition32R10PRVal := by
  change addLP (normGapFuel 171 SixPartition32R10PRLRaw) (normGapFuel 171 SixPartition32R10PRRRaw) = SixPartition32R10PRVal
  rw [SixPartition32R10PRLEq,SixPartition32R10PRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R10PEq : normGapFuel 173 SixPartition32R10PRaw = SixPartition32R10PVal := by
  change addLP (normGapFuel 172 SixPartition32R10PLRaw) (normGapFuel 172 SixPartition32R10PRRaw) = SixPartition32R10PVal
  rw [SixPartition32R10PLEq,SixPartition32R10PREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R10QLLEq : normGapFuel 118 SixPartition32R10QLLRaw = SixPartition32R10QLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R10QLREq : normGapFuel 118 SixPartition32R10QLRRaw = SixPartition32R10QLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R10QLEq : normGapFuel 119 SixPartition32R10QLRaw = SixPartition32R10QLVal := by
  change addLP (normGapFuel 118 SixPartition32R10QLLRaw) (normGapFuel 118 SixPartition32R10QLRRaw) = SixPartition32R10QLVal
  rw [SixPartition32R10QLLEq,SixPartition32R10QLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R10QRLEq : normGapFuel 118 SixPartition32R10QRLRaw = SixPartition32R10QRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R10QRREq : normGapFuel 118 SixPartition32R10QRRRaw = SixPartition32R10QRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R10QREq : normGapFuel 119 SixPartition32R10QRRaw = SixPartition32R10QRVal := by
  change addLP (normGapFuel 118 SixPartition32R10QRLRaw) (normGapFuel 118 SixPartition32R10QRRRaw) = SixPartition32R10QRVal
  rw [SixPartition32R10QRLEq,SixPartition32R10QRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R10QEq : normGapFuel 120 SixPartition32R10QRaw = SixPartition32R10QVal := by
  change addLP (normGapFuel 119 SixPartition32R10QLRaw) (normGapFuel 119 SixPartition32R10QRRaw) = SixPartition32R10QVal
  rw [SixPartition32R10QLEq,SixPartition32R10QREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap32CompRow10 : normGapLP SixGap32Row10=normGapLP (compLP SixGap32CertRow10.1 SixGap32CertRow10.2) := by
  change normGapFuel 173 SixPartition32R10PRaw=normGapFuel 120 SixPartition32R10QRaw
  rw [SixPartition32R10PEq,SixPartition32R10QEq]
  rfl

def typedRowShape32_211 : LPoly := [(4,(-1,-1,-1,0,0,0)),(2,(-1,-1,-1,0,0,1)),(2,(-1,-1,0,-1,0,-1)),(4,(-1,-1,0,-1,0,0)),(2,(-1,-1,0,0,0,-1)),(13,(-1,-1,0,0,0,0)),(2,(-1,-1,0,0,0,1)),(-1,(-1,-1,1,-1,0,-1)),(2,(-1,-1,1,-1,0,0)),(2,(-1,-1,1,0,0,-1)),(4,(-1,-1,1,0,0,0)),(6,(-1,0,-1,0,0,0)),(4,(-1,0,-1,0,0,1)),(4,(-1,0,-1,0,1,0)),(4,(-1,0,-1,0,1,1)),(2,(-1,0,-1,1,1,0)),(-1,(-1,0,-1,1,1,1)),(2,(-1,0,0,-1,0,-1)),(4,(-1,0,0,-1,0,0)),(4,(-1,0,0,0,0,-1))]
def typedRowShape32_212 : LPoly := [(19,(-1,0,0,0,0,0)),(4,(-1,0,0,0,0,1)),(6,(-1,0,0,0,1,-1)),(19,(-1,0,0,0,1,0)),(6,(-1,0,0,0,1,1)),(4,(-1,0,0,1,1,0)),(2,(-1,0,0,1,1,1)),(-1,(-1,0,1,-1,0,-1)),(2,(-1,0,1,-1,0,0)),(4,(-1,0,1,0,0,-1)),(6,(-1,0,1,0,0,0)),(4,(-1,0,1,0,1,-1)),(4,(-1,0,1,0,1,0)),(2,(-1,1,-1,0,1,0)),(2,(-1,1,-1,0,1,1)),(2,(-1,1,-1,1,1,0)),(-1,(-1,1,-1,1,1,1)),(4,(-1,1,0,0,1,-1)),(13,(-1,1,0,0,1,0)),(4,(-1,1,0,0,1,1))]
def typedRowShape32_213 : LPoly := [(4,(-1,1,0,1,1,0)),(2,(-1,1,0,1,1,1)),(2,(-1,1,1,0,1,-1)),(2,(-1,1,1,0,1,0)),(-1,(0,-1,-1,0,-1,0)),(-1,(0,-1,-1,0,-1,1)),(6,(0,-1,-1,0,0,0)),(4,(0,-1,-1,0,0,1)),(2,(0,-1,-1,1,0,0)),(-1,(0,-1,-1,1,0,1)),(2,(0,-1,0,-1,-1,-1)),(4,(0,-1,0,-1,-1,0)),(2,(0,-1,0,-1,0,-1)),(4,(0,-1,0,-1,0,0)),(-1,(0,-1,0,0,-1,-1)),(-3,(0,-1,0,0,-1,0)),(-1,(0,-1,0,0,-1,1)),(6,(0,-1,0,0,0,-1)),(26,(0,-1,0,0,0,0)),(6,(0,-1,0,0,0,1))]
def typedRowShape32_214 : LPoly := [(4,(0,-1,0,1,0,0)),(2,(0,-1,0,1,0,1)),(-1,(0,-1,1,-1,-1,-1)),(2,(0,-1,1,-1,-1,0)),(-1,(0,-1,1,-1,0,-1)),(2,(0,-1,1,-1,0,0)),(-1,(0,-1,1,0,-1,-1)),(-1,(0,-1,1,0,-1,0)),(4,(0,-1,1,0,0,-1)),(6,(0,-1,1,0,0,0)),(2,(0,0,-1,0,-1,0)),(2,(0,0,-1,0,-1,1)),(26,(0,0,-1,0,0,0)),(20,(0,0,-1,0,0,1)),(2,(0,0,-1,0,1,0)),(2,(0,0,-1,0,1,1)),(4,(0,0,-1,1,0,0)),(-2,(0,0,-1,1,0,1)),(4,(0,0,0,-1,0,-1)),(8,(0,0,0,-1,0,0))]
def typedRowShape32_215 : LPoly := [(2,(0,0,0,0,-1,-1)),(6,(0,0,0,0,-1,0)),(2,(0,0,0,0,-1,1)),(26,(0,0,0,0,0,-1)),(102,(0,0,0,0,0,0)),(26,(0,0,0,0,0,1)),(2,(0,0,0,0,1,-1)),(6,(0,0,0,0,1,0)),(2,(0,0,0,0,1,1)),(8,(0,0,0,1,0,0)),(4,(0,0,0,1,0,1)),(-2,(0,0,1,-1,0,-1)),(4,(0,0,1,-1,0,0)),(2,(0,0,1,0,-1,-1)),(2,(0,0,1,0,-1,0)),(20,(0,0,1,0,0,-1)),(26,(0,0,1,0,0,0)),(2,(0,0,1,0,1,-1)),(2,(0,0,1,0,1,0)),(6,(0,1,-1,0,0,0))]
def typedRowShape32_216 : LPoly := [(4,(0,1,-1,0,0,1)),(-1,(0,1,-1,0,1,0)),(-1,(0,1,-1,0,1,1)),(2,(0,1,-1,1,0,0)),(-1,(0,1,-1,1,0,1)),(2,(0,1,-1,1,1,0)),(-1,(0,1,-1,1,1,1)),(2,(0,1,0,-1,0,-1)),(4,(0,1,0,-1,0,0)),(6,(0,1,0,0,0,-1)),(26,(0,1,0,0,0,0)),(6,(0,1,0,0,0,1)),(-1,(0,1,0,0,1,-1)),(-3,(0,1,0,0,1,0)),(-1,(0,1,0,0,1,1)),(4,(0,1,0,1,0,0)),(2,(0,1,0,1,0,1)),(4,(0,1,0,1,1,0)),(2,(0,1,0,1,1,1)),(-1,(0,1,1,-1,0,-1))]
def typedRowShape32_217 : LPoly := [(2,(0,1,1,-1,0,0)),(4,(0,1,1,0,0,-1)),(6,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,-1)),(-1,(0,1,1,0,1,0)),(2,(1,-1,-1,0,-1,0)),(2,(1,-1,-1,0,-1,1)),(2,(1,-1,0,-1,-1,-1)),(4,(1,-1,0,-1,-1,0)),(4,(1,-1,0,0,-1,-1)),(13,(1,-1,0,0,-1,0)),(4,(1,-1,0,0,-1,1)),(-1,(1,-1,1,-1,-1,-1)),(2,(1,-1,1,-1,-1,0)),(2,(1,-1,1,0,-1,-1)),(2,(1,-1,1,0,-1,0)),(4,(1,0,-1,0,-1,0)),(4,(1,0,-1,0,-1,1)),(6,(1,0,-1,0,0,0)),(4,(1,0,-1,0,0,1))]
def typedRowShape32_218 : LPoly := [(2,(1,0,-1,1,0,0)),(-1,(1,0,-1,1,0,1)),(2,(1,0,0,-1,-1,-1)),(4,(1,0,0,-1,-1,0)),(6,(1,0,0,0,-1,-1)),(19,(1,0,0,0,-1,0)),(6,(1,0,0,0,-1,1)),(4,(1,0,0,0,0,-1)),(19,(1,0,0,0,0,0)),(4,(1,0,0,0,0,1)),(4,(1,0,0,1,0,0)),(2,(1,0,0,1,0,1)),(-1,(1,0,1,-1,-1,-1)),(2,(1,0,1,-1,-1,0)),(4,(1,0,1,0,-1,-1)),(4,(1,0,1,0,-1,0)),(4,(1,0,1,0,0,-1)),(6,(1,0,1,0,0,0)),(4,(1,1,-1,0,0,0)),(2,(1,1,-1,0,0,1))]
def typedRowShape32_219 : LPoly := [(2,(1,1,-1,1,0,0)),(-1,(1,1,-1,1,0,1)),(2,(1,1,0,0,0,-1)),(13,(1,1,0,0,0,0)),(2,(1,1,0,0,0,1)),(4,(1,1,0,1,0,0)),(2,(1,1,0,1,0,1)),(2,(1,1,1,0,0,-1)),(4,(1,1,1,0,0,0))]
def SixGap32Row11 : LPoly := (((typedRowShape32_211++typedRowShape32_212)++(typedRowShape32_213++typedRowShape32_214))++((typedRowShape32_215++typedRowShape32_216)++(typedRowShape32_217++(typedRowShape32_218++typedRowShape32_219))))
def typedRowShape32_220 : CompList := [(4,(0,0,0,-1,0,0),(0,0,1,0,0,-1)),(2,(1,0,0,-1,-1,0),(0,0,1,0,0,-1)),(2,(0,0,-1,0,0,1),(0,-1,0,1,0,0)),(2,(0,0,1,0,0,-1),(0,-1,0,-1,0,0)),(2,(0,0,1,0,0,-1),(1,-1,0,-1,-1,0)),(2,(0,0,1,0,0,-1),(-1,0,0,-1,0,0)),(2,(1,0,-1,0,-1,1),(-1,-1,0,0,0,0)),(2,(1,-1,0,0,-1,0),(-1,0,-1,0,0,0)),(2,(1,0,0,0,-1,1),(-1,-1,0,0,0,0)),(6,(1,0,0,0,-1,0),(-1,-1,0,0,0,0)),(2,(1,0,0,0,-1,-1),(-1,-1,0,0,0,0)),(2,(1,-1,0,0,-1,0),(-1,0,1,0,0,0)),(2,(1,-1,0,0,-1,0),(-1,0,1,0,0,-1)),(2,(0,0,1,0,0,-1),(-1,-1,0,-1,0,0))]
def typedRowShape32_221 : CompList := [(2,(0,0,1,0,0,-1),(0,-1,0,-1,-1,0))]
def typedRowShape32_222 : Residual := [(52,(0,0,0,0,0,-1)),(8,(1,0,0,0,-1,1)),(26,(1,0,0,0,-1,0)),(8,(1,0,0,0,-1,-1)),(8,(0,0,0,-1,0,0)),(8,(0,0,0,-1,0,-1)),(4,(1,0,0,-1,-1,0)),(4,(1,0,0,-1,-1,-1)),(8,(-1,0,1,0,1,0)),(4,(-1,0,1,0,1,-1)),(52,(0,0,1,0,0,0)),(4,(0,0,1,0,0,-1)),(8,(1,0,1,0,-1,0)),(8,(1,0,1,0,-1,-1)),(8,(0,0,1,-1,0,0)),(4,(1,0,1,-1,-1,0)),(4,(0,-1,-1,1,0,0)),(8,(0,-1,-1,0,0,1)),(12,(0,-1,-1,0,0,0)),(4,(1,-1,-1,0,-1,1))]
def typedRowShape32_223 : Residual := [(4,(1,-1,-1,0,-1,0)),(4,(0,-1,0,1,0,1)),(4,(0,-1,0,1,0,0)),(12,(0,-1,0,0,0,1)),(52,(0,-1,0,0,0,0)),(12,(0,-1,0,0,0,-1)),(8,(1,-1,0,0,-1,1)),(14,(1,-1,0,0,-1,0)),(8,(1,-1,0,0,-1,-1)),(4,(0,-1,0,-1,0,0)),(4,(0,-1,0,-1,0,-1)),(4,(1,-1,0,-1,-1,0)),(4,(1,-1,0,-1,-1,-1)),(12,(0,-1,1,0,0,0)),(8,(0,-1,1,0,0,-1)),(4,(1,-1,1,0,-1,0)),(4,(1,-1,1,0,-1,-1)),(4,(0,-1,1,-1,0,0)),(4,(1,-1,1,-1,-1,0)),(8,(-1,0,-1,0,0,1))]
def typedRowShape32_224 : Residual := [(8,(-1,0,-1,0,0,0)),(4,(0,0,-1,0,-1,1)),(4,(0,0,-1,0,-1,0)),(8,(-1,0,0,0,0,1)),(38,(-1,0,0,0,0,0)),(8,(-1,0,0,0,0,-1)),(4,(0,0,0,0,-1,1)),(12,(0,0,0,0,-1,0)),(4,(0,0,0,0,-1,-1)),(4,(-1,0,0,-1,0,0)),(4,(-1,0,0,-1,0,-1)),(8,(-1,0,1,0,0,0)),(4,(-1,0,1,0,0,-1)),(4,(0,0,1,0,-1,0)),(4,(0,0,1,0,-1,-1)),(4,(-1,0,1,-1,0,0)),(4,(-1,-1,-1,0,0,1)),(8,(-1,-1,-1,0,0,0)),(4,(-1,-1,0,0,0,1)),(2,(-1,-1,0,0,0,0))]
def typedRowShape32_225 : Residual := [(4,(-1,-1,0,0,0,-1)),(4,(-1,-1,0,-1,0,0)),(4,(-1,-1,0,-1,0,-1)),(4,(0,-1,0,-1,-1,0)),(4,(0,-1,0,-1,-1,-1)),(8,(-1,-1,1,0,0,0)),(4,(-1,-1,1,0,0,-1)),(4,(-1,-1,1,-1,0,0)),(4,(0,-1,1,-1,-1,0))]
def SixGap32CertRow11 : CertRow := ((typedRowShape32_220++typedRowShape32_221),((typedRowShape32_222++typedRowShape32_223)++(typedRowShape32_224++typedRowShape32_225)))
def typedRowShape32_226 : LPoly := [(4,(-1,-1,-1,0,0,0)),(2,(-1,-1,-1,0,0,1)),(2,(-1,-1,0,-1,0,-1)),(4,(-1,-1,0,-1,0,0)),(2,(-1,-1,0,0,0,-1)),(13,(-1,-1,0,0,0,0)),(2,(-1,-1,0,0,0,1)),(-1,(-1,-1,1,-1,0,-1)),(2,(-1,-1,1,-1,0,0)),(2,(-1,-1,1,0,0,-1)),(4,(-1,-1,1,0,0,0)),(6,(-1,0,-1,0,0,0)),(4,(-1,0,-1,0,0,1)),(4,(-1,0,-1,0,1,0)),(4,(-1,0,-1,0,1,1)),(2,(-1,0,-1,1,1,0)),(-1,(-1,0,-1,1,1,1)),(2,(-1,0,0,-1,0,-1)),(4,(-1,0,0,-1,0,0)),(4,(-1,0,0,0,0,-1))]
def typedRowShape32_227 : LPoly := [(19,(-1,0,0,0,0,0))]
def SixPartition32R11PLLLRaw : LPoly := (typedRowShape32_226++typedRowShape32_227)
def typedRowShape32_228 : LPoly := [(19,(1,0,0,0,0,0)),(4,(1,0,0,0,0,1)),(4,(1,0,0,1,0,0)),(2,(1,0,0,1,0,1)),(-1,(1,0,1,-1,-1,-1)),(2,(1,0,1,-1,-1,0)),(4,(1,0,1,0,-1,-1)),(4,(1,0,1,0,-1,0)),(4,(1,0,1,0,0,-1)),(6,(1,0,1,0,0,0)),(4,(1,1,-1,0,0,0)),(2,(1,1,-1,0,0,1)),(2,(1,1,-1,1,0,0)),(-1,(1,1,-1,1,0,1)),(2,(1,1,0,0,0,-1)),(13,(1,1,0,0,0,0)),(2,(1,1,0,0,0,1)),(4,(1,1,0,1,0,0)),(2,(1,1,0,1,0,1)),(2,(1,1,1,0,0,-1))]
def typedRowShape32_229 : LPoly := [(4,(1,1,1,0,0,0))]
def SixPartition32R11PLLLVal : LPoly := (typedRowShape32_228++typedRowShape32_229)

def typedRowShape32_230 : LPoly := [(4,(-1,0,0,0,0,1)),(6,(-1,0,0,0,1,-1)),(19,(-1,0,0,0,1,0)),(6,(-1,0,0,0,1,1)),(4,(-1,0,0,1,1,0)),(2,(-1,0,0,1,1,1)),(-1,(-1,0,1,-1,0,-1)),(2,(-1,0,1,-1,0,0)),(4,(-1,0,1,0,0,-1)),(6,(-1,0,1,0,0,0)),(4,(-1,0,1,0,1,-1)),(4,(-1,0,1,0,1,0)),(2,(-1,1,-1,0,1,0)),(2,(-1,1,-1,0,1,1)),(2,(-1,1,-1,1,1,0)),(-1,(-1,1,-1,1,1,1)),(4,(-1,1,0,0,1,-1)),(13,(-1,1,0,0,1,0)),(4,(-1,1,0,0,1,1)),(4,(-1,1,0,1,1,0))]
def typedRowShape32_231 : LPoly := [(2,(-1,1,0,1,1,1))]
def SixPartition32R11PLLRRaw : LPoly := (typedRowShape32_230++typedRowShape32_231)
def typedRowShape32_232 : LPoly := [(2,(1,-1,0,-1,-1,-1)),(4,(1,-1,0,-1,-1,0)),(4,(1,-1,0,0,-1,-1)),(13,(1,-1,0,0,-1,0)),(4,(1,-1,0,0,-1,1)),(-1,(1,-1,1,-1,-1,-1)),(2,(1,-1,1,-1,-1,0)),(2,(1,-1,1,0,-1,-1)),(2,(1,-1,1,0,-1,0)),(4,(1,0,-1,0,-1,0)),(4,(1,0,-1,0,-1,1)),(6,(1,0,-1,0,0,0)),(4,(1,0,-1,0,0,1)),(2,(1,0,-1,1,0,0)),(-1,(1,0,-1,1,0,1)),(2,(1,0,0,-1,-1,-1)),(4,(1,0,0,-1,-1,0)),(6,(1,0,0,0,-1,-1)),(19,(1,0,0,0,-1,0)),(6,(1,0,0,0,-1,1))]
def typedRowShape32_233 : LPoly := [(4,(1,0,0,0,0,-1))]
def SixPartition32R11PLLRVal : LPoly := (typedRowShape32_232++typedRowShape32_233)

def SixPartition32R11PLLRaw : LPoly := SixPartition32R11PLLLRaw++SixPartition32R11PLLRRaw
def typedRowShape32_234 : LPoly := [(2,(1,-1,0,-1,-1,-1)),(4,(1,-1,0,-1,-1,0)),(4,(1,-1,0,0,-1,-1)),(13,(1,-1,0,0,-1,0)),(4,(1,-1,0,0,-1,1)),(-1,(1,-1,1,-1,-1,-1)),(2,(1,-1,1,-1,-1,0)),(2,(1,-1,1,0,-1,-1)),(2,(1,-1,1,0,-1,0)),(4,(1,0,-1,0,-1,0)),(4,(1,0,-1,0,-1,1)),(6,(1,0,-1,0,0,0)),(4,(1,0,-1,0,0,1)),(2,(1,0,-1,1,0,0)),(-1,(1,0,-1,1,0,1)),(2,(1,0,0,-1,-1,-1)),(4,(1,0,0,-1,-1,0)),(6,(1,0,0,0,-1,-1)),(19,(1,0,0,0,-1,0)),(6,(1,0,0,0,-1,1))]
def typedRowShape32_235 : LPoly := [(4,(1,0,0,0,0,-1)),(19,(1,0,0,0,0,0)),(4,(1,0,0,0,0,1)),(4,(1,0,0,1,0,0)),(2,(1,0,0,1,0,1)),(-1,(1,0,1,-1,-1,-1)),(2,(1,0,1,-1,-1,0)),(4,(1,0,1,0,-1,-1)),(4,(1,0,1,0,-1,0)),(4,(1,0,1,0,0,-1)),(6,(1,0,1,0,0,0)),(4,(1,1,-1,0,0,0)),(2,(1,1,-1,0,0,1)),(2,(1,1,-1,1,0,0)),(-1,(1,1,-1,1,0,1)),(2,(1,1,0,0,0,-1)),(13,(1,1,0,0,0,0)),(2,(1,1,0,0,0,1)),(4,(1,1,0,1,0,0)),(2,(1,1,0,1,0,1))]
def typedRowShape32_236 : LPoly := [(2,(1,1,1,0,0,-1)),(4,(1,1,1,0,0,0))]
def SixPartition32R11PLLVal : LPoly := (typedRowShape32_234++(typedRowShape32_235++typedRowShape32_236))

def typedRowShape32_237 : LPoly := [(2,(-1,1,1,0,1,-1)),(2,(-1,1,1,0,1,0)),(-1,(0,-1,-1,0,-1,0)),(-1,(0,-1,-1,0,-1,1)),(6,(0,-1,-1,0,0,0)),(4,(0,-1,-1,0,0,1)),(2,(0,-1,-1,1,0,0)),(-1,(0,-1,-1,1,0,1)),(2,(0,-1,0,-1,-1,-1)),(4,(0,-1,0,-1,-1,0)),(2,(0,-1,0,-1,0,-1)),(4,(0,-1,0,-1,0,0)),(-1,(0,-1,0,0,-1,-1)),(-3,(0,-1,0,0,-1,0)),(-1,(0,-1,0,0,-1,1)),(6,(0,-1,0,0,0,-1)),(26,(0,-1,0,0,0,0)),(6,(0,-1,0,0,0,1)),(4,(0,-1,0,1,0,0)),(2,(0,-1,0,1,0,1))]
def typedRowShape32_238 : LPoly := [(-1,(0,-1,1,-1,-1,-1))]
def SixPartition32R11PLRLRaw : LPoly := (typedRowShape32_237++typedRowShape32_238)
def typedRowShape32_239 : LPoly := [(-1,(0,1,-1,1,1,1)),(2,(0,1,0,-1,0,-1)),(4,(0,1,0,-1,0,0)),(6,(0,1,0,0,0,-1)),(26,(0,1,0,0,0,0)),(6,(0,1,0,0,0,1)),(-1,(0,1,0,0,1,-1)),(-3,(0,1,0,0,1,0)),(-1,(0,1,0,0,1,1)),(4,(0,1,0,1,0,0)),(2,(0,1,0,1,0,1)),(4,(0,1,0,1,1,0)),(2,(0,1,0,1,1,1)),(-1,(0,1,1,-1,0,-1)),(2,(0,1,1,-1,0,0)),(4,(0,1,1,0,0,-1)),(6,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,-1)),(-1,(0,1,1,0,1,0)),(2,(1,-1,-1,0,-1,0))]
def typedRowShape32_240 : LPoly := [(2,(1,-1,-1,0,-1,1))]
def SixPartition32R11PLRLVal : LPoly := (typedRowShape32_239++typedRowShape32_240)

def typedRowShape32_241 : LPoly := [(2,(0,-1,1,-1,-1,0)),(-1,(0,-1,1,-1,0,-1)),(2,(0,-1,1,-1,0,0)),(-1,(0,-1,1,0,-1,-1)),(-1,(0,-1,1,0,-1,0)),(4,(0,-1,1,0,0,-1)),(6,(0,-1,1,0,0,0)),(2,(0,0,-1,0,-1,0)),(2,(0,0,-1,0,-1,1)),(26,(0,0,-1,0,0,0)),(20,(0,0,-1,0,0,1)),(2,(0,0,-1,0,1,0)),(2,(0,0,-1,0,1,1)),(4,(0,0,-1,1,0,0)),(-2,(0,0,-1,1,0,1)),(4,(0,0,0,-1,0,-1)),(8,(0,0,0,-1,0,0)),(2,(0,0,0,0,-1,-1)),(6,(0,0,0,0,-1,0)),(2,(0,0,0,0,-1,1))]
def typedRowShape32_242 : LPoly := [(26,(0,0,0,0,0,-1))]
def SixPartition32R11PLRRRaw : LPoly := (typedRowShape32_241++typedRowShape32_242)
def typedRowShape32_243 : LPoly := [(26,(0,0,0,0,0,1)),(2,(0,0,0,0,1,-1)),(6,(0,0,0,0,1,0)),(2,(0,0,0,0,1,1)),(8,(0,0,0,1,0,0)),(4,(0,0,0,1,0,1)),(-2,(0,0,1,-1,0,-1)),(4,(0,0,1,-1,0,0)),(2,(0,0,1,0,-1,-1)),(2,(0,0,1,0,-1,0)),(20,(0,0,1,0,0,-1)),(26,(0,0,1,0,0,0)),(2,(0,0,1,0,1,-1)),(2,(0,0,1,0,1,0)),(6,(0,1,-1,0,0,0)),(4,(0,1,-1,0,0,1)),(-1,(0,1,-1,0,1,0)),(-1,(0,1,-1,0,1,1)),(2,(0,1,-1,1,0,0)),(-1,(0,1,-1,1,0,1))]
def typedRowShape32_244 : LPoly := [(2,(0,1,-1,1,1,0))]
def SixPartition32R11PLRRVal : LPoly := (typedRowShape32_243++typedRowShape32_244)

def SixPartition32R11PLRRaw : LPoly := SixPartition32R11PLRLRaw++SixPartition32R11PLRRRaw
def typedRowShape32_245 : LPoly := [(26,(0,0,0,0,0,1)),(2,(0,0,0,0,1,-1)),(6,(0,0,0,0,1,0)),(2,(0,0,0,0,1,1)),(8,(0,0,0,1,0,0)),(4,(0,0,0,1,0,1)),(-2,(0,0,1,-1,0,-1)),(4,(0,0,1,-1,0,0)),(2,(0,0,1,0,-1,-1)),(2,(0,0,1,0,-1,0)),(20,(0,0,1,0,0,-1)),(26,(0,0,1,0,0,0)),(2,(0,0,1,0,1,-1)),(2,(0,0,1,0,1,0)),(6,(0,1,-1,0,0,0)),(4,(0,1,-1,0,0,1)),(-1,(0,1,-1,0,1,0)),(-1,(0,1,-1,0,1,1)),(2,(0,1,-1,1,0,0)),(-1,(0,1,-1,1,0,1))]
def typedRowShape32_246 : LPoly := [(2,(0,1,-1,1,1,0)),(-1,(0,1,-1,1,1,1)),(2,(0,1,0,-1,0,-1)),(4,(0,1,0,-1,0,0)),(6,(0,1,0,0,0,-1)),(26,(0,1,0,0,0,0)),(6,(0,1,0,0,0,1)),(-1,(0,1,0,0,1,-1)),(-3,(0,1,0,0,1,0)),(-1,(0,1,0,0,1,1)),(4,(0,1,0,1,0,0)),(2,(0,1,0,1,0,1)),(4,(0,1,0,1,1,0)),(2,(0,1,0,1,1,1)),(-1,(0,1,1,-1,0,-1)),(2,(0,1,1,-1,0,0)),(4,(0,1,1,0,0,-1)),(6,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,-1)),(-1,(0,1,1,0,1,0))]
def typedRowShape32_247 : LPoly := [(2,(1,-1,-1,0,-1,0)),(2,(1,-1,-1,0,-1,1))]
def SixPartition32R11PLRVal : LPoly := (typedRowShape32_245++(typedRowShape32_246++typedRowShape32_247))

def SixPartition32R11PLRaw : LPoly := SixPartition32R11PLLRaw++SixPartition32R11PLRRaw
def typedRowShape32_248 : LPoly := [(26,(0,0,0,0,0,1)),(2,(0,0,0,0,1,-1)),(6,(0,0,0,0,1,0)),(2,(0,0,0,0,1,1)),(8,(0,0,0,1,0,0)),(4,(0,0,0,1,0,1)),(-2,(0,0,1,-1,0,-1)),(4,(0,0,1,-1,0,0)),(2,(0,0,1,0,-1,-1)),(2,(0,0,1,0,-1,0)),(20,(0,0,1,0,0,-1)),(26,(0,0,1,0,0,0)),(2,(0,0,1,0,1,-1)),(2,(0,0,1,0,1,0)),(6,(0,1,-1,0,0,0)),(4,(0,1,-1,0,0,1)),(-1,(0,1,-1,0,1,0)),(-1,(0,1,-1,0,1,1)),(2,(0,1,-1,1,0,0)),(-1,(0,1,-1,1,0,1))]
def typedRowShape32_249 : LPoly := [(2,(0,1,-1,1,1,0)),(-1,(0,1,-1,1,1,1)),(2,(0,1,0,-1,0,-1)),(4,(0,1,0,-1,0,0)),(6,(0,1,0,0,0,-1)),(26,(0,1,0,0,0,0)),(6,(0,1,0,0,0,1)),(-1,(0,1,0,0,1,-1)),(-3,(0,1,0,0,1,0)),(-1,(0,1,0,0,1,1)),(4,(0,1,0,1,0,0)),(2,(0,1,0,1,0,1)),(4,(0,1,0,1,1,0)),(2,(0,1,0,1,1,1)),(-1,(0,1,1,-1,0,-1)),(2,(0,1,1,-1,0,0)),(4,(0,1,1,0,0,-1)),(6,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,-1)),(-1,(0,1,1,0,1,0))]
def typedRowShape32_250 : LPoly := [(2,(1,-1,-1,0,-1,0)),(2,(1,-1,-1,0,-1,1)),(2,(1,-1,0,-1,-1,-1)),(4,(1,-1,0,-1,-1,0)),(4,(1,-1,0,0,-1,-1)),(13,(1,-1,0,0,-1,0)),(4,(1,-1,0,0,-1,1)),(-1,(1,-1,1,-1,-1,-1)),(2,(1,-1,1,-1,-1,0)),(2,(1,-1,1,0,-1,-1)),(2,(1,-1,1,0,-1,0)),(4,(1,0,-1,0,-1,0)),(4,(1,0,-1,0,-1,1)),(6,(1,0,-1,0,0,0)),(4,(1,0,-1,0,0,1)),(2,(1,0,-1,1,0,0)),(-1,(1,0,-1,1,0,1)),(2,(1,0,0,-1,-1,-1)),(4,(1,0,0,-1,-1,0)),(6,(1,0,0,0,-1,-1))]
def typedRowShape32_251 : LPoly := [(19,(1,0,0,0,-1,0)),(6,(1,0,0,0,-1,1)),(4,(1,0,0,0,0,-1)),(19,(1,0,0,0,0,0)),(4,(1,0,0,0,0,1)),(4,(1,0,0,1,0,0)),(2,(1,0,0,1,0,1)),(-1,(1,0,1,-1,-1,-1)),(2,(1,0,1,-1,-1,0)),(4,(1,0,1,0,-1,-1)),(4,(1,0,1,0,-1,0)),(4,(1,0,1,0,0,-1)),(6,(1,0,1,0,0,0)),(4,(1,1,-1,0,0,0)),(2,(1,1,-1,0,0,1)),(2,(1,1,-1,1,0,0)),(-1,(1,1,-1,1,0,1)),(2,(1,1,0,0,0,-1)),(13,(1,1,0,0,0,0)),(2,(1,1,0,0,0,1))]
def typedRowShape32_252 : LPoly := [(4,(1,1,0,1,0,0)),(2,(1,1,0,1,0,1)),(2,(1,1,1,0,0,-1)),(4,(1,1,1,0,0,0))]
def SixPartition32R11PLVal : LPoly := ((typedRowShape32_248++typedRowShape32_249)++(typedRowShape32_250++(typedRowShape32_251++typedRowShape32_252)))

def typedRowShape32_253 : LPoly := [(102,(0,0,0,0,0,0)),(26,(0,0,0,0,0,1)),(2,(0,0,0,0,1,-1)),(6,(0,0,0,0,1,0)),(2,(0,0,0,0,1,1)),(8,(0,0,0,1,0,0)),(4,(0,0,0,1,0,1)),(-2,(0,0,1,-1,0,-1)),(4,(0,0,1,-1,0,0)),(2,(0,0,1,0,-1,-1)),(2,(0,0,1,0,-1,0)),(20,(0,0,1,0,0,-1)),(26,(0,0,1,0,0,0)),(2,(0,0,1,0,1,-1)),(2,(0,0,1,0,1,0)),(6,(0,1,-1,0,0,0)),(4,(0,1,-1,0,0,1)),(-1,(0,1,-1,0,1,0)),(-1,(0,1,-1,0,1,1)),(2,(0,1,-1,1,0,0))]
def typedRowShape32_254 : LPoly := [(-1,(0,1,-1,1,0,1))]
def SixPartition32R11PRLLRaw : LPoly := (typedRowShape32_253++typedRowShape32_254)
def SixPartition32R11PRLLVal : LPoly := [(26,(0,0,0,0,0,1)),(2,(0,0,0,0,1,-1)),(6,(0,0,0,0,1,0)),(2,(0,0,0,0,1,1)),(8,(0,0,0,1,0,0)),(4,(0,0,0,1,0,1)),(-2,(0,0,1,-1,0,-1)),(4,(0,0,1,-1,0,0)),(2,(0,0,1,0,-1,-1)),(2,(0,0,1,0,-1,0)),(20,(0,0,1,0,0,-1)),(26,(0,0,1,0,0,0)),(2,(0,0,1,0,1,-1)),(2,(0,0,1,0,1,0)),(6,(0,1,-1,0,0,0)),(4,(0,1,-1,0,0,1)),(-1,(0,1,-1,0,1,0)),(-1,(0,1,-1,0,1,1)),(2,(0,1,-1,1,0,0)),(-1,(0,1,-1,1,0,1))]

def typedRowShape32_255 : LPoly := [(2,(0,1,-1,1,1,0)),(-1,(0,1,-1,1,1,1)),(2,(0,1,0,-1,0,-1)),(4,(0,1,0,-1,0,0)),(6,(0,1,0,0,0,-1)),(26,(0,1,0,0,0,0)),(6,(0,1,0,0,0,1)),(-1,(0,1,0,0,1,-1)),(-3,(0,1,0,0,1,0)),(-1,(0,1,0,0,1,1)),(4,(0,1,0,1,0,0)),(2,(0,1,0,1,0,1)),(4,(0,1,0,1,1,0)),(2,(0,1,0,1,1,1)),(-1,(0,1,1,-1,0,-1)),(2,(0,1,1,-1,0,0)),(4,(0,1,1,0,0,-1)),(6,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,-1)),(-1,(0,1,1,0,1,0))]
def typedRowShape32_256 : LPoly := [(2,(1,-1,-1,0,-1,0))]
def SixPartition32R11PRLRRaw : LPoly := (typedRowShape32_255++typedRowShape32_256)
def typedRowShape32_257 : LPoly := [(2,(0,1,-1,1,1,0)),(-1,(0,1,-1,1,1,1)),(2,(0,1,0,-1,0,-1)),(4,(0,1,0,-1,0,0)),(6,(0,1,0,0,0,-1)),(26,(0,1,0,0,0,0)),(6,(0,1,0,0,0,1)),(-1,(0,1,0,0,1,-1)),(-3,(0,1,0,0,1,0)),(-1,(0,1,0,0,1,1)),(4,(0,1,0,1,0,0)),(2,(0,1,0,1,0,1)),(4,(0,1,0,1,1,0)),(2,(0,1,0,1,1,1)),(-1,(0,1,1,-1,0,-1)),(2,(0,1,1,-1,0,0)),(4,(0,1,1,0,0,-1)),(6,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,-1)),(-1,(0,1,1,0,1,0))]
def typedRowShape32_258 : LPoly := [(2,(1,-1,-1,0,-1,0))]
def SixPartition32R11PRLRVal : LPoly := (typedRowShape32_257++typedRowShape32_258)

def SixPartition32R11PRLRaw : LPoly := SixPartition32R11PRLLRaw++SixPartition32R11PRLRRaw
def typedRowShape32_259 : LPoly := [(26,(0,0,0,0,0,1)),(2,(0,0,0,0,1,-1)),(6,(0,0,0,0,1,0)),(2,(0,0,0,0,1,1)),(8,(0,0,0,1,0,0)),(4,(0,0,0,1,0,1)),(-2,(0,0,1,-1,0,-1)),(4,(0,0,1,-1,0,0)),(2,(0,0,1,0,-1,-1)),(2,(0,0,1,0,-1,0)),(20,(0,0,1,0,0,-1)),(26,(0,0,1,0,0,0)),(2,(0,0,1,0,1,-1)),(2,(0,0,1,0,1,0)),(6,(0,1,-1,0,0,0)),(4,(0,1,-1,0,0,1)),(-1,(0,1,-1,0,1,0)),(-1,(0,1,-1,0,1,1)),(2,(0,1,-1,1,0,0)),(-1,(0,1,-1,1,0,1))]
def typedRowShape32_260 : LPoly := [(2,(0,1,-1,1,1,0)),(-1,(0,1,-1,1,1,1)),(2,(0,1,0,-1,0,-1)),(4,(0,1,0,-1,0,0)),(6,(0,1,0,0,0,-1)),(26,(0,1,0,0,0,0)),(6,(0,1,0,0,0,1)),(-1,(0,1,0,0,1,-1)),(-3,(0,1,0,0,1,0)),(-1,(0,1,0,0,1,1)),(4,(0,1,0,1,0,0)),(2,(0,1,0,1,0,1)),(4,(0,1,0,1,1,0)),(2,(0,1,0,1,1,1)),(-1,(0,1,1,-1,0,-1)),(2,(0,1,1,-1,0,0)),(4,(0,1,1,0,0,-1)),(6,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,-1)),(-1,(0,1,1,0,1,0))]
def typedRowShape32_261 : LPoly := [(2,(1,-1,-1,0,-1,0))]
def SixPartition32R11PRLVal : LPoly := (typedRowShape32_259++(typedRowShape32_260++typedRowShape32_261))

def typedRowShape32_262 : LPoly := [(2,(1,-1,-1,0,-1,1)),(2,(1,-1,0,-1,-1,-1)),(4,(1,-1,0,-1,-1,0)),(4,(1,-1,0,0,-1,-1)),(13,(1,-1,0,0,-1,0)),(4,(1,-1,0,0,-1,1)),(-1,(1,-1,1,-1,-1,-1)),(2,(1,-1,1,-1,-1,0)),(2,(1,-1,1,0,-1,-1)),(2,(1,-1,1,0,-1,0)),(4,(1,0,-1,0,-1,0)),(4,(1,0,-1,0,-1,1)),(6,(1,0,-1,0,0,0)),(4,(1,0,-1,0,0,1)),(2,(1,0,-1,1,0,0)),(-1,(1,0,-1,1,0,1)),(2,(1,0,0,-1,-1,-1)),(4,(1,0,0,-1,-1,0)),(6,(1,0,0,0,-1,-1)),(19,(1,0,0,0,-1,0))]
def typedRowShape32_263 : LPoly := [(6,(1,0,0,0,-1,1))]
def SixPartition32R11PRRLRaw : LPoly := (typedRowShape32_262++typedRowShape32_263)
def typedRowShape32_264 : LPoly := [(2,(1,-1,-1,0,-1,1)),(2,(1,-1,0,-1,-1,-1)),(4,(1,-1,0,-1,-1,0)),(4,(1,-1,0,0,-1,-1)),(13,(1,-1,0,0,-1,0)),(4,(1,-1,0,0,-1,1)),(-1,(1,-1,1,-1,-1,-1)),(2,(1,-1,1,-1,-1,0)),(2,(1,-1,1,0,-1,-1)),(2,(1,-1,1,0,-1,0)),(4,(1,0,-1,0,-1,0)),(4,(1,0,-1,0,-1,1)),(6,(1,0,-1,0,0,0)),(4,(1,0,-1,0,0,1)),(2,(1,0,-1,1,0,0)),(-1,(1,0,-1,1,0,1)),(2,(1,0,0,-1,-1,-1)),(4,(1,0,0,-1,-1,0)),(6,(1,0,0,0,-1,-1)),(19,(1,0,0,0,-1,0))]
def typedRowShape32_265 : LPoly := [(6,(1,0,0,0,-1,1))]
def SixPartition32R11PRRLVal : LPoly := (typedRowShape32_264++typedRowShape32_265)

def typedRowShape32_266 : LPoly := [(4,(1,0,0,0,0,-1)),(19,(1,0,0,0,0,0)),(4,(1,0,0,0,0,1)),(4,(1,0,0,1,0,0)),(2,(1,0,0,1,0,1)),(-1,(1,0,1,-1,-1,-1)),(2,(1,0,1,-1,-1,0)),(4,(1,0,1,0,-1,-1)),(4,(1,0,1,0,-1,0)),(4,(1,0,1,0,0,-1)),(6,(1,0,1,0,0,0)),(4,(1,1,-1,0,0,0)),(2,(1,1,-1,0,0,1)),(2,(1,1,-1,1,0,0)),(-1,(1,1,-1,1,0,1)),(2,(1,1,0,0,0,-1)),(13,(1,1,0,0,0,0)),(2,(1,1,0,0,0,1)),(4,(1,1,0,1,0,0)),(2,(1,1,0,1,0,1))]
def typedRowShape32_267 : LPoly := [(2,(1,1,1,0,0,-1)),(4,(1,1,1,0,0,0))]
def SixPartition32R11PRRRRaw : LPoly := (typedRowShape32_266++typedRowShape32_267)
def typedRowShape32_268 : LPoly := [(4,(1,0,0,0,0,-1)),(19,(1,0,0,0,0,0)),(4,(1,0,0,0,0,1)),(4,(1,0,0,1,0,0)),(2,(1,0,0,1,0,1)),(-1,(1,0,1,-1,-1,-1)),(2,(1,0,1,-1,-1,0)),(4,(1,0,1,0,-1,-1)),(4,(1,0,1,0,-1,0)),(4,(1,0,1,0,0,-1)),(6,(1,0,1,0,0,0)),(4,(1,1,-1,0,0,0)),(2,(1,1,-1,0,0,1)),(2,(1,1,-1,1,0,0)),(-1,(1,1,-1,1,0,1)),(2,(1,1,0,0,0,-1)),(13,(1,1,0,0,0,0)),(2,(1,1,0,0,0,1)),(4,(1,1,0,1,0,0)),(2,(1,1,0,1,0,1))]
def typedRowShape32_269 : LPoly := [(2,(1,1,1,0,0,-1)),(4,(1,1,1,0,0,0))]
def SixPartition32R11PRRRVal : LPoly := (typedRowShape32_268++typedRowShape32_269)

def SixPartition32R11PRRRaw : LPoly := SixPartition32R11PRRLRaw++SixPartition32R11PRRRRaw
def typedRowShape32_270 : LPoly := [(2,(1,-1,-1,0,-1,1)),(2,(1,-1,0,-1,-1,-1)),(4,(1,-1,0,-1,-1,0)),(4,(1,-1,0,0,-1,-1)),(13,(1,-1,0,0,-1,0)),(4,(1,-1,0,0,-1,1)),(-1,(1,-1,1,-1,-1,-1)),(2,(1,-1,1,-1,-1,0)),(2,(1,-1,1,0,-1,-1)),(2,(1,-1,1,0,-1,0)),(4,(1,0,-1,0,-1,0)),(4,(1,0,-1,0,-1,1)),(6,(1,0,-1,0,0,0)),(4,(1,0,-1,0,0,1)),(2,(1,0,-1,1,0,0)),(-1,(1,0,-1,1,0,1)),(2,(1,0,0,-1,-1,-1)),(4,(1,0,0,-1,-1,0)),(6,(1,0,0,0,-1,-1)),(19,(1,0,0,0,-1,0))]
def typedRowShape32_271 : LPoly := [(6,(1,0,0,0,-1,1)),(4,(1,0,0,0,0,-1)),(19,(1,0,0,0,0,0)),(4,(1,0,0,0,0,1)),(4,(1,0,0,1,0,0)),(2,(1,0,0,1,0,1)),(-1,(1,0,1,-1,-1,-1)),(2,(1,0,1,-1,-1,0)),(4,(1,0,1,0,-1,-1)),(4,(1,0,1,0,-1,0)),(4,(1,0,1,0,0,-1)),(6,(1,0,1,0,0,0)),(4,(1,1,-1,0,0,0)),(2,(1,1,-1,0,0,1)),(2,(1,1,-1,1,0,0)),(-1,(1,1,-1,1,0,1)),(2,(1,1,0,0,0,-1)),(13,(1,1,0,0,0,0)),(2,(1,1,0,0,0,1)),(4,(1,1,0,1,0,0))]
def typedRowShape32_272 : LPoly := [(2,(1,1,0,1,0,1)),(2,(1,1,1,0,0,-1)),(4,(1,1,1,0,0,0))]
def SixPartition32R11PRRVal : LPoly := (typedRowShape32_270++(typedRowShape32_271++typedRowShape32_272))

def SixPartition32R11PRRaw : LPoly := SixPartition32R11PRLRaw++SixPartition32R11PRRRaw
def typedRowShape32_273 : LPoly := [(26,(0,0,0,0,0,1)),(2,(0,0,0,0,1,-1)),(6,(0,0,0,0,1,0)),(2,(0,0,0,0,1,1)),(8,(0,0,0,1,0,0)),(4,(0,0,0,1,0,1)),(-2,(0,0,1,-1,0,-1)),(4,(0,0,1,-1,0,0)),(2,(0,0,1,0,-1,-1)),(2,(0,0,1,0,-1,0)),(20,(0,0,1,0,0,-1)),(26,(0,0,1,0,0,0)),(2,(0,0,1,0,1,-1)),(2,(0,0,1,0,1,0)),(6,(0,1,-1,0,0,0)),(4,(0,1,-1,0,0,1)),(-1,(0,1,-1,0,1,0)),(-1,(0,1,-1,0,1,1)),(2,(0,1,-1,1,0,0)),(-1,(0,1,-1,1,0,1))]
def typedRowShape32_274 : LPoly := [(2,(0,1,-1,1,1,0)),(-1,(0,1,-1,1,1,1)),(2,(0,1,0,-1,0,-1)),(4,(0,1,0,-1,0,0)),(6,(0,1,0,0,0,-1)),(26,(0,1,0,0,0,0)),(6,(0,1,0,0,0,1)),(-1,(0,1,0,0,1,-1)),(-3,(0,1,0,0,1,0)),(-1,(0,1,0,0,1,1)),(4,(0,1,0,1,0,0)),(2,(0,1,0,1,0,1)),(4,(0,1,0,1,1,0)),(2,(0,1,0,1,1,1)),(-1,(0,1,1,-1,0,-1)),(2,(0,1,1,-1,0,0)),(4,(0,1,1,0,0,-1)),(6,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,-1)),(-1,(0,1,1,0,1,0))]
def typedRowShape32_275 : LPoly := [(2,(1,-1,-1,0,-1,0)),(2,(1,-1,-1,0,-1,1)),(2,(1,-1,0,-1,-1,-1)),(4,(1,-1,0,-1,-1,0)),(4,(1,-1,0,0,-1,-1)),(13,(1,-1,0,0,-1,0)),(4,(1,-1,0,0,-1,1)),(-1,(1,-1,1,-1,-1,-1)),(2,(1,-1,1,-1,-1,0)),(2,(1,-1,1,0,-1,-1)),(2,(1,-1,1,0,-1,0)),(4,(1,0,-1,0,-1,0)),(4,(1,0,-1,0,-1,1)),(6,(1,0,-1,0,0,0)),(4,(1,0,-1,0,0,1)),(2,(1,0,-1,1,0,0)),(-1,(1,0,-1,1,0,1)),(2,(1,0,0,-1,-1,-1)),(4,(1,0,0,-1,-1,0)),(6,(1,0,0,0,-1,-1))]
def typedRowShape32_276 : LPoly := [(19,(1,0,0,0,-1,0)),(6,(1,0,0,0,-1,1)),(4,(1,0,0,0,0,-1)),(19,(1,0,0,0,0,0)),(4,(1,0,0,0,0,1)),(4,(1,0,0,1,0,0)),(2,(1,0,0,1,0,1)),(-1,(1,0,1,-1,-1,-1)),(2,(1,0,1,-1,-1,0)),(4,(1,0,1,0,-1,-1)),(4,(1,0,1,0,-1,0)),(4,(1,0,1,0,0,-1)),(6,(1,0,1,0,0,0)),(4,(1,1,-1,0,0,0)),(2,(1,1,-1,0,0,1)),(2,(1,1,-1,1,0,0)),(-1,(1,1,-1,1,0,1)),(2,(1,1,0,0,0,-1)),(13,(1,1,0,0,0,0)),(2,(1,1,0,0,0,1))]
def typedRowShape32_277 : LPoly := [(4,(1,1,0,1,0,0)),(2,(1,1,0,1,0,1)),(2,(1,1,1,0,0,-1)),(4,(1,1,1,0,0,0))]
def SixPartition32R11PRVal : LPoly := ((typedRowShape32_273++typedRowShape32_274)++(typedRowShape32_275++(typedRowShape32_276++typedRowShape32_277)))

def SixPartition32R11PRaw : LPoly := SixPartition32R11PLRaw++SixPartition32R11PRRaw
def typedRowShape32_278 : LPoly := [(52,(0,0,0,0,0,1)),(4,(0,0,0,0,1,-1)),(12,(0,0,0,0,1,0)),(4,(0,0,0,0,1,1)),(16,(0,0,0,1,0,0)),(8,(0,0,0,1,0,1)),(-4,(0,0,1,-1,0,-1)),(8,(0,0,1,-1,0,0)),(4,(0,0,1,0,-1,-1)),(4,(0,0,1,0,-1,0)),(40,(0,0,1,0,0,-1)),(52,(0,0,1,0,0,0)),(4,(0,0,1,0,1,-1)),(4,(0,0,1,0,1,0)),(12,(0,1,-1,0,0,0)),(8,(0,1,-1,0,0,1)),(-2,(0,1,-1,0,1,0)),(-2,(0,1,-1,0,1,1)),(4,(0,1,-1,1,0,0)),(-2,(0,1,-1,1,0,1))]
def typedRowShape32_279 : LPoly := [(4,(0,1,-1,1,1,0)),(-2,(0,1,-1,1,1,1)),(4,(0,1,0,-1,0,-1)),(8,(0,1,0,-1,0,0)),(12,(0,1,0,0,0,-1)),(52,(0,1,0,0,0,0)),(12,(0,1,0,0,0,1)),(-2,(0,1,0,0,1,-1)),(-6,(0,1,0,0,1,0)),(-2,(0,1,0,0,1,1)),(8,(0,1,0,1,0,0)),(4,(0,1,0,1,0,1)),(8,(0,1,0,1,1,0)),(4,(0,1,0,1,1,1)),(-2,(0,1,1,-1,0,-1)),(4,(0,1,1,-1,0,0)),(8,(0,1,1,0,0,-1)),(12,(0,1,1,0,0,0)),(-2,(0,1,1,0,1,-1)),(-2,(0,1,1,0,1,0))]
def typedRowShape32_280 : LPoly := [(4,(1,-1,-1,0,-1,0)),(4,(1,-1,-1,0,-1,1)),(4,(1,-1,0,-1,-1,-1)),(8,(1,-1,0,-1,-1,0)),(8,(1,-1,0,0,-1,-1)),(26,(1,-1,0,0,-1,0)),(8,(1,-1,0,0,-1,1)),(-2,(1,-1,1,-1,-1,-1)),(4,(1,-1,1,-1,-1,0)),(4,(1,-1,1,0,-1,-1)),(4,(1,-1,1,0,-1,0)),(8,(1,0,-1,0,-1,0)),(8,(1,0,-1,0,-1,1)),(12,(1,0,-1,0,0,0)),(8,(1,0,-1,0,0,1)),(4,(1,0,-1,1,0,0)),(-2,(1,0,-1,1,0,1)),(4,(1,0,0,-1,-1,-1)),(8,(1,0,0,-1,-1,0)),(12,(1,0,0,0,-1,-1))]
def typedRowShape32_281 : LPoly := [(38,(1,0,0,0,-1,0)),(12,(1,0,0,0,-1,1)),(8,(1,0,0,0,0,-1)),(38,(1,0,0,0,0,0)),(8,(1,0,0,0,0,1)),(8,(1,0,0,1,0,0)),(4,(1,0,0,1,0,1)),(-2,(1,0,1,-1,-1,-1)),(4,(1,0,1,-1,-1,0)),(8,(1,0,1,0,-1,-1)),(8,(1,0,1,0,-1,0)),(8,(1,0,1,0,0,-1)),(12,(1,0,1,0,0,0)),(8,(1,1,-1,0,0,0)),(4,(1,1,-1,0,0,1)),(4,(1,1,-1,1,0,0)),(-2,(1,1,-1,1,0,1)),(4,(1,1,0,0,0,-1)),(26,(1,1,0,0,0,0)),(4,(1,1,0,0,0,1))]
def typedRowShape32_282 : LPoly := [(8,(1,1,0,1,0,0)),(4,(1,1,0,1,0,1)),(4,(1,1,1,0,0,-1)),(8,(1,1,1,0,0,0))]
def SixPartition32R11PVal : LPoly := ((typedRowShape32_278++typedRowShape32_279)++(typedRowShape32_280++(typedRowShape32_281++typedRowShape32_282)))

def typedRowShape32_283 : LPoly := [(8,(0,0,0,-1,0,0)),(8,(0,0,1,0,0,-1)),(-4,(0,0,1,-1,0,-1)),(4,(1,0,0,-1,-1,0)),(4,(0,0,1,0,0,-1)),(-2,(1,0,1,-1,-1,-1)),(4,(0,0,-1,0,0,1)),(4,(0,-1,0,1,0,0)),(-2,(0,-1,-1,1,0,1)),(4,(0,0,1,0,0,-1)),(4,(0,-1,0,-1,0,0)),(-2,(0,-1,1,-1,0,-1)),(4,(0,0,1,0,0,-1)),(4,(1,-1,0,-1,-1,0)),(-2,(1,-1,1,-1,-1,-1)),(4,(0,0,1,0,0,-1)),(4,(-1,0,0,-1,0,0)),(-2,(-1,0,1,-1,0,-1)),(4,(1,0,-1,0,-1,1)),(4,(-1,-1,0,0,0,0))]
def typedRowShape32_284 : LPoly := [(-2,(0,-1,-1,0,-1,1)),(4,(1,-1,0,0,-1,0)),(4,(-1,0,-1,0,0,0)),(-2,(0,-1,-1,0,-1,0)),(4,(1,0,0,0,-1,1)),(4,(-1,-1,0,0,0,0)),(-2,(0,-1,0,0,-1,1)),(12,(1,0,0,0,-1,0))]
def SixPartition32R11QLLRaw : LPoly := (typedRowShape32_283++typedRowShape32_284)
def typedRowShape32_285 : LPoly := [(8,(0,0,0,1,0,0)),(-4,(0,0,1,-1,0,-1)),(28,(0,0,1,0,0,-1)),(-2,(0,1,-1,1,0,1)),(4,(0,1,0,-1,0,0)),(-2,(0,1,0,0,1,-1)),(4,(0,1,0,1,0,0)),(-2,(0,1,1,-1,0,-1)),(-2,(0,1,1,0,1,-1)),(-2,(0,1,1,0,1,0)),(4,(1,-1,0,-1,-1,0)),(4,(1,-1,0,0,-1,0)),(-2,(1,-1,1,-1,-1,-1)),(4,(1,0,-1,0,-1,1)),(-2,(1,0,-1,1,0,1)),(4,(1,0,0,-1,-1,0)),(12,(1,0,0,0,-1,0)),(4,(1,0,0,0,-1,1)),(4,(1,0,0,1,0,0)),(-2,(1,0,1,-1,-1,-1))]
def typedRowShape32_286 : LPoly := [(4,(1,0,1,0,0,0)),(8,(1,1,0,0,0,0))]
def SixPartition32R11QLLVal : LPoly := (typedRowShape32_285++typedRowShape32_286)

def typedRowShape32_287 : LPoly := [(12,(-1,-1,0,0,0,0)),(-6,(0,-1,0,0,-1,0)),(4,(1,0,0,0,-1,-1)),(4,(-1,-1,0,0,0,0)),(-2,(0,-1,0,0,-1,-1)),(4,(1,-1,0,0,-1,0)),(4,(-1,0,1,0,0,0)),(-2,(0,-1,1,0,-1,0)),(4,(1,-1,0,0,-1,0)),(4,(-1,0,1,0,0,-1)),(-2,(0,-1,1,0,-1,-1)),(4,(0,0,1,0,0,-1)),(4,(-1,-1,0,-1,0,0)),(-2,(-1,-1,1,-1,0,-1)),(4,(0,0,1,0,0,-1)),(4,(0,-1,0,-1,-1,0)),(-2,(0,-1,1,-1,-1,-1)),(52,(0,0,0,0,0,-1)),(8,(1,0,0,0,-1,1)),(26,(1,0,0,0,-1,0))]
def typedRowShape32_288 : LPoly := [(8,(1,0,0,0,-1,-1)),(8,(0,0,0,-1,0,0)),(8,(0,0,0,-1,0,-1)),(4,(1,0,0,-1,-1,0)),(4,(1,0,0,-1,-1,-1)),(8,(-1,0,1,0,1,0)),(4,(-1,0,1,0,1,-1)),(52,(0,0,1,0,0,0)),(4,(0,0,1,0,0,-1))]
def SixPartition32R11QLRRaw : LPoly := (typedRowShape32_287++typedRowShape32_288)
def typedRowShape32_289 : LPoly := [(52,(0,0,0,0,0,1)),(8,(0,0,0,1,0,0)),(8,(0,0,0,1,0,1)),(12,(0,0,1,0,0,-1)),(52,(0,0,1,0,0,0)),(-2,(0,1,-1,0,1,0)),(-2,(0,1,-1,0,1,1)),(-2,(0,1,-1,1,1,1)),(-6,(0,1,0,0,1,0)),(-2,(0,1,0,0,1,1)),(4,(0,1,0,1,1,0)),(8,(1,-1,0,0,-1,0)),(8,(1,0,-1,0,-1,0)),(4,(1,0,-1,0,-1,1)),(4,(1,0,-1,0,0,0)),(4,(1,0,-1,0,0,1)),(4,(1,0,0,-1,-1,-1)),(4,(1,0,0,-1,-1,0)),(12,(1,0,0,0,-1,-1)),(26,(1,0,0,0,-1,0))]
def typedRowShape32_290 : LPoly := [(8,(1,0,0,0,-1,1)),(-2,(1,1,-1,1,0,1)),(16,(1,1,0,0,0,0)),(4,(1,1,0,1,0,0))]
def SixPartition32R11QLRVal : LPoly := (typedRowShape32_289++typedRowShape32_290)

def SixPartition32R11QLRaw : LPoly := SixPartition32R11QLLRaw++SixPartition32R11QLRRaw
def typedRowShape32_291 : LPoly := [(52,(0,0,0,0,0,1)),(16,(0,0,0,1,0,0)),(8,(0,0,0,1,0,1)),(-4,(0,0,1,-1,0,-1)),(40,(0,0,1,0,0,-1)),(52,(0,0,1,0,0,0)),(-2,(0,1,-1,0,1,0)),(-2,(0,1,-1,0,1,1)),(-2,(0,1,-1,1,0,1)),(-2,(0,1,-1,1,1,1)),(4,(0,1,0,-1,0,0)),(-2,(0,1,0,0,1,-1)),(-6,(0,1,0,0,1,0)),(-2,(0,1,0,0,1,1)),(4,(0,1,0,1,0,0)),(4,(0,1,0,1,1,0)),(-2,(0,1,1,-1,0,-1)),(-2,(0,1,1,0,1,-1)),(-2,(0,1,1,0,1,0)),(4,(1,-1,0,-1,-1,0))]
def typedRowShape32_292 : LPoly := [(12,(1,-1,0,0,-1,0)),(-2,(1,-1,1,-1,-1,-1)),(8,(1,0,-1,0,-1,0)),(8,(1,0,-1,0,-1,1)),(4,(1,0,-1,0,0,0)),(4,(1,0,-1,0,0,1)),(-2,(1,0,-1,1,0,1)),(4,(1,0,0,-1,-1,-1)),(8,(1,0,0,-1,-1,0)),(12,(1,0,0,0,-1,-1)),(38,(1,0,0,0,-1,0)),(12,(1,0,0,0,-1,1)),(4,(1,0,0,1,0,0)),(-2,(1,0,1,-1,-1,-1)),(4,(1,0,1,0,0,0)),(-2,(1,1,-1,1,0,1)),(24,(1,1,0,0,0,0)),(4,(1,1,0,1,0,0))]
def SixPartition32R11QLVal : LPoly := (typedRowShape32_291++typedRowShape32_292)

def typedRowShape32_293 : LPoly := [(8,(1,0,1,0,-1,0)),(8,(1,0,1,0,-1,-1)),(8,(0,0,1,-1,0,0)),(4,(1,0,1,-1,-1,0)),(4,(0,-1,-1,1,0,0)),(8,(0,-1,-1,0,0,1)),(12,(0,-1,-1,0,0,0)),(4,(1,-1,-1,0,-1,1)),(4,(1,-1,-1,0,-1,0)),(4,(0,-1,0,1,0,1)),(4,(0,-1,0,1,0,0)),(12,(0,-1,0,0,0,1)),(52,(0,-1,0,0,0,0)),(12,(0,-1,0,0,0,-1)),(8,(1,-1,0,0,-1,1)),(14,(1,-1,0,0,-1,0)),(8,(1,-1,0,0,-1,-1)),(4,(0,-1,0,-1,0,0)),(4,(0,-1,0,-1,0,-1)),(4,(1,-1,0,-1,-1,0))]
def typedRowShape32_294 : LPoly := [(4,(1,-1,0,-1,-1,-1)),(12,(0,-1,1,0,0,0)),(8,(0,-1,1,0,0,-1)),(4,(1,-1,1,0,-1,0)),(4,(1,-1,1,0,-1,-1)),(4,(0,-1,1,-1,0,0)),(4,(1,-1,1,-1,-1,0)),(8,(-1,0,-1,0,0,1))]
def SixPartition32R11QRLRaw : LPoly := (typedRowShape32_293++typedRowShape32_294)
def typedRowShape32_295 : LPoly := [(8,(0,0,1,-1,0,0)),(12,(0,1,-1,0,0,0)),(8,(0,1,-1,0,0,1)),(4,(0,1,-1,1,0,0)),(4,(0,1,0,-1,0,-1)),(4,(0,1,0,-1,0,0)),(12,(0,1,0,0,0,-1)),(52,(0,1,0,0,0,0)),(12,(0,1,0,0,0,1)),(4,(0,1,0,1,0,0)),(4,(0,1,0,1,0,1)),(4,(0,1,1,-1,0,0)),(8,(0,1,1,0,0,-1)),(12,(0,1,1,0,0,0)),(4,(1,-1,-1,0,-1,0)),(4,(1,-1,-1,0,-1,1)),(4,(1,-1,0,-1,-1,-1)),(4,(1,-1,0,-1,-1,0)),(8,(1,-1,0,0,-1,-1)),(14,(1,-1,0,0,-1,0))]
def typedRowShape32_296 : LPoly := [(8,(1,-1,0,0,-1,1)),(4,(1,-1,1,-1,-1,0)),(4,(1,-1,1,0,-1,-1)),(4,(1,-1,1,0,-1,0)),(4,(1,0,1,-1,-1,0)),(8,(1,0,1,0,-1,-1)),(8,(1,0,1,0,-1,0)),(8,(1,0,1,0,0,-1))]
def SixPartition32R11QRLVal : LPoly := (typedRowShape32_295++typedRowShape32_296)

def typedRowShape32_297 : LPoly := [(8,(-1,0,-1,0,0,0)),(4,(0,0,-1,0,-1,1)),(4,(0,0,-1,0,-1,0)),(8,(-1,0,0,0,0,1)),(38,(-1,0,0,0,0,0)),(8,(-1,0,0,0,0,-1)),(4,(0,0,0,0,-1,1)),(12,(0,0,0,0,-1,0)),(4,(0,0,0,0,-1,-1)),(4,(-1,0,0,-1,0,0)),(4,(-1,0,0,-1,0,-1)),(8,(-1,0,1,0,0,0)),(4,(-1,0,1,0,0,-1)),(4,(0,0,1,0,-1,0)),(4,(0,0,1,0,-1,-1)),(4,(-1,0,1,-1,0,0)),(4,(-1,-1,-1,0,0,1)),(8,(-1,-1,-1,0,0,0)),(4,(-1,-1,0,0,0,1)),(2,(-1,-1,0,0,0,0))]
def typedRowShape32_298 : LPoly := [(4,(-1,-1,0,0,0,-1)),(4,(-1,-1,0,-1,0,0)),(4,(-1,-1,0,-1,0,-1)),(4,(0,-1,0,-1,-1,0)),(4,(0,-1,0,-1,-1,-1)),(8,(-1,-1,1,0,0,0)),(4,(-1,-1,1,0,0,-1)),(4,(-1,-1,1,-1,0,0)),(4,(0,-1,1,-1,-1,0))]
def SixPartition32R11QRRRaw : LPoly := (typedRowShape32_297++typedRowShape32_298)
def typedRowShape32_299 : LPoly := [(4,(0,0,0,0,1,-1)),(12,(0,0,0,0,1,0)),(4,(0,0,0,0,1,1)),(4,(0,0,1,0,-1,-1)),(4,(0,0,1,0,-1,0)),(4,(0,0,1,0,1,-1)),(4,(0,0,1,0,1,0)),(4,(0,1,-1,1,1,0)),(4,(0,1,0,1,1,0)),(4,(0,1,0,1,1,1)),(8,(1,0,-1,0,0,0)),(4,(1,0,-1,0,0,1)),(4,(1,0,-1,1,0,0)),(8,(1,0,0,0,0,-1)),(38,(1,0,0,0,0,0)),(8,(1,0,0,0,0,1)),(4,(1,0,0,1,0,0)),(4,(1,0,0,1,0,1)),(8,(1,0,1,0,0,0)),(8,(1,1,-1,0,0,0))]
def typedRowShape32_300 : LPoly := [(4,(1,1,-1,0,0,1)),(4,(1,1,-1,1,0,0)),(4,(1,1,0,0,0,-1)),(2,(1,1,0,0,0,0)),(4,(1,1,0,0,0,1)),(4,(1,1,0,1,0,0)),(4,(1,1,0,1,0,1)),(4,(1,1,1,0,0,-1)),(8,(1,1,1,0,0,0))]
def SixPartition32R11QRRVal : LPoly := (typedRowShape32_299++typedRowShape32_300)

def SixPartition32R11QRRaw : LPoly := SixPartition32R11QRLRaw++SixPartition32R11QRRRaw
def typedRowShape32_301 : LPoly := [(4,(0,0,0,0,1,-1)),(12,(0,0,0,0,1,0)),(4,(0,0,0,0,1,1)),(8,(0,0,1,-1,0,0)),(4,(0,0,1,0,-1,-1)),(4,(0,0,1,0,-1,0)),(4,(0,0,1,0,1,-1)),(4,(0,0,1,0,1,0)),(12,(0,1,-1,0,0,0)),(8,(0,1,-1,0,0,1)),(4,(0,1,-1,1,0,0)),(4,(0,1,-1,1,1,0)),(4,(0,1,0,-1,0,-1)),(4,(0,1,0,-1,0,0)),(12,(0,1,0,0,0,-1)),(52,(0,1,0,0,0,0)),(12,(0,1,0,0,0,1)),(4,(0,1,0,1,0,0)),(4,(0,1,0,1,0,1)),(4,(0,1,0,1,1,0))]
def typedRowShape32_302 : LPoly := [(4,(0,1,0,1,1,1)),(4,(0,1,1,-1,0,0)),(8,(0,1,1,0,0,-1)),(12,(0,1,1,0,0,0)),(4,(1,-1,-1,0,-1,0)),(4,(1,-1,-1,0,-1,1)),(4,(1,-1,0,-1,-1,-1)),(4,(1,-1,0,-1,-1,0)),(8,(1,-1,0,0,-1,-1)),(14,(1,-1,0,0,-1,0)),(8,(1,-1,0,0,-1,1)),(4,(1,-1,1,-1,-1,0)),(4,(1,-1,1,0,-1,-1)),(4,(1,-1,1,0,-1,0)),(8,(1,0,-1,0,0,0)),(4,(1,0,-1,0,0,1)),(4,(1,0,-1,1,0,0)),(8,(1,0,0,0,0,-1)),(38,(1,0,0,0,0,0)),(8,(1,0,0,0,0,1))]
def typedRowShape32_303 : LPoly := [(4,(1,0,0,1,0,0)),(4,(1,0,0,1,0,1)),(4,(1,0,1,-1,-1,0)),(8,(1,0,1,0,-1,-1)),(8,(1,0,1,0,-1,0)),(8,(1,0,1,0,0,-1)),(8,(1,0,1,0,0,0)),(8,(1,1,-1,0,0,0)),(4,(1,1,-1,0,0,1)),(4,(1,1,-1,1,0,0)),(4,(1,1,0,0,0,-1)),(2,(1,1,0,0,0,0)),(4,(1,1,0,0,0,1)),(4,(1,1,0,1,0,0)),(4,(1,1,0,1,0,1)),(4,(1,1,1,0,0,-1)),(8,(1,1,1,0,0,0))]
def SixPartition32R11QRVal : LPoly := (typedRowShape32_301++(typedRowShape32_302++typedRowShape32_303))

def SixPartition32R11QRaw : LPoly := SixPartition32R11QLRaw++SixPartition32R11QRRaw
def typedRowShape32_304 : LPoly := [(52,(0,0,0,0,0,1)),(4,(0,0,0,0,1,-1)),(12,(0,0,0,0,1,0)),(4,(0,0,0,0,1,1)),(16,(0,0,0,1,0,0)),(8,(0,0,0,1,0,1)),(-4,(0,0,1,-1,0,-1)),(8,(0,0,1,-1,0,0)),(4,(0,0,1,0,-1,-1)),(4,(0,0,1,0,-1,0)),(40,(0,0,1,0,0,-1)),(52,(0,0,1,0,0,0)),(4,(0,0,1,0,1,-1)),(4,(0,0,1,0,1,0)),(12,(0,1,-1,0,0,0)),(8,(0,1,-1,0,0,1)),(-2,(0,1,-1,0,1,0)),(-2,(0,1,-1,0,1,1)),(4,(0,1,-1,1,0,0)),(-2,(0,1,-1,1,0,1))]
def typedRowShape32_305 : LPoly := [(4,(0,1,-1,1,1,0)),(-2,(0,1,-1,1,1,1)),(4,(0,1,0,-1,0,-1)),(8,(0,1,0,-1,0,0)),(12,(0,1,0,0,0,-1)),(52,(0,1,0,0,0,0)),(12,(0,1,0,0,0,1)),(-2,(0,1,0,0,1,-1)),(-6,(0,1,0,0,1,0)),(-2,(0,1,0,0,1,1)),(8,(0,1,0,1,0,0)),(4,(0,1,0,1,0,1)),(8,(0,1,0,1,1,0)),(4,(0,1,0,1,1,1)),(-2,(0,1,1,-1,0,-1)),(4,(0,1,1,-1,0,0)),(8,(0,1,1,0,0,-1)),(12,(0,1,1,0,0,0)),(-2,(0,1,1,0,1,-1)),(-2,(0,1,1,0,1,0))]
def typedRowShape32_306 : LPoly := [(4,(1,-1,-1,0,-1,0)),(4,(1,-1,-1,0,-1,1)),(4,(1,-1,0,-1,-1,-1)),(8,(1,-1,0,-1,-1,0)),(8,(1,-1,0,0,-1,-1)),(26,(1,-1,0,0,-1,0)),(8,(1,-1,0,0,-1,1)),(-2,(1,-1,1,-1,-1,-1)),(4,(1,-1,1,-1,-1,0)),(4,(1,-1,1,0,-1,-1)),(4,(1,-1,1,0,-1,0)),(8,(1,0,-1,0,-1,0)),(8,(1,0,-1,0,-1,1)),(12,(1,0,-1,0,0,0)),(8,(1,0,-1,0,0,1)),(4,(1,0,-1,1,0,0)),(-2,(1,0,-1,1,0,1)),(4,(1,0,0,-1,-1,-1)),(8,(1,0,0,-1,-1,0)),(12,(1,0,0,0,-1,-1))]
def typedRowShape32_307 : LPoly := [(38,(1,0,0,0,-1,0)),(12,(1,0,0,0,-1,1)),(8,(1,0,0,0,0,-1)),(38,(1,0,0,0,0,0)),(8,(1,0,0,0,0,1)),(8,(1,0,0,1,0,0)),(4,(1,0,0,1,0,1)),(-2,(1,0,1,-1,-1,-1)),(4,(1,0,1,-1,-1,0)),(8,(1,0,1,0,-1,-1)),(8,(1,0,1,0,-1,0)),(8,(1,0,1,0,0,-1)),(12,(1,0,1,0,0,0)),(8,(1,1,-1,0,0,0)),(4,(1,1,-1,0,0,1)),(4,(1,1,-1,1,0,0)),(-2,(1,1,-1,1,0,1)),(4,(1,1,0,0,0,-1)),(26,(1,1,0,0,0,0)),(4,(1,1,0,0,0,1))]
def typedRowShape32_308 : LPoly := [(8,(1,1,0,1,0,0)),(4,(1,1,0,1,0,1)),(4,(1,1,1,0,0,-1)),(8,(1,1,1,0,0,0))]
def SixPartition32R11QVal : LPoly := ((typedRowShape32_304++typedRowShape32_305)++(typedRowShape32_306++(typedRowShape32_307++typedRowShape32_308)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R11PLLLEq : normGapFuel 166 SixPartition32R11PLLLRaw = SixPartition32R11PLLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R11PLLREq : normGapFuel 166 SixPartition32R11PLLRRaw = SixPartition32R11PLLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R11PLLEq : normGapFuel 167 SixPartition32R11PLLRaw = SixPartition32R11PLLVal := by
  change addLP (normGapFuel 166 SixPartition32R11PLLLRaw) (normGapFuel 166 SixPartition32R11PLLRRaw) = SixPartition32R11PLLVal
  rw [SixPartition32R11PLLLEq,SixPartition32R11PLLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R11PLRLEq : normGapFuel 166 SixPartition32R11PLRLRaw = SixPartition32R11PLRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R11PLRREq : normGapFuel 166 SixPartition32R11PLRRRaw = SixPartition32R11PLRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R11PLREq : normGapFuel 167 SixPartition32R11PLRRaw = SixPartition32R11PLRVal := by
  change addLP (normGapFuel 166 SixPartition32R11PLRLRaw) (normGapFuel 166 SixPartition32R11PLRRRaw) = SixPartition32R11PLRVal
  rw [SixPartition32R11PLRLEq,SixPartition32R11PLRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R11PLEq : normGapFuel 168 SixPartition32R11PLRaw = SixPartition32R11PLVal := by
  change addLP (normGapFuel 167 SixPartition32R11PLLRaw) (normGapFuel 167 SixPartition32R11PLRRaw) = SixPartition32R11PLVal
  rw [SixPartition32R11PLLEq,SixPartition32R11PLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R11PRLLEq : normGapFuel 166 SixPartition32R11PRLLRaw = SixPartition32R11PRLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R11PRLREq : normGapFuel 166 SixPartition32R11PRLRRaw = SixPartition32R11PRLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R11PRLEq : normGapFuel 167 SixPartition32R11PRLRaw = SixPartition32R11PRLVal := by
  change addLP (normGapFuel 166 SixPartition32R11PRLLRaw) (normGapFuel 166 SixPartition32R11PRLRRaw) = SixPartition32R11PRLVal
  rw [SixPartition32R11PRLLEq,SixPartition32R11PRLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R11PRRLEq : normGapFuel 166 SixPartition32R11PRRLRaw = SixPartition32R11PRRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R11PRRREq : normGapFuel 166 SixPartition32R11PRRRRaw = SixPartition32R11PRRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R11PRREq : normGapFuel 167 SixPartition32R11PRRRaw = SixPartition32R11PRRVal := by
  change addLP (normGapFuel 166 SixPartition32R11PRRLRaw) (normGapFuel 166 SixPartition32R11PRRRRaw) = SixPartition32R11PRRVal
  rw [SixPartition32R11PRRLEq,SixPartition32R11PRRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R11PREq : normGapFuel 168 SixPartition32R11PRRaw = SixPartition32R11PRVal := by
  change addLP (normGapFuel 167 SixPartition32R11PRLRaw) (normGapFuel 167 SixPartition32R11PRRRaw) = SixPartition32R11PRVal
  rw [SixPartition32R11PRLEq,SixPartition32R11PRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R11PEq : normGapFuel 169 SixPartition32R11PRaw = SixPartition32R11PVal := by
  change addLP (normGapFuel 168 SixPartition32R11PLRaw) (normGapFuel 168 SixPartition32R11PRRaw) = SixPartition32R11PVal
  rw [SixPartition32R11PLEq,SixPartition32R11PREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R11QLLEq : normGapFuel 112 SixPartition32R11QLLRaw = SixPartition32R11QLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R11QLREq : normGapFuel 112 SixPartition32R11QLRRaw = SixPartition32R11QLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R11QLEq : normGapFuel 113 SixPartition32R11QLRaw = SixPartition32R11QLVal := by
  change addLP (normGapFuel 112 SixPartition32R11QLLRaw) (normGapFuel 112 SixPartition32R11QLRRaw) = SixPartition32R11QLVal
  rw [SixPartition32R11QLLEq,SixPartition32R11QLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R11QRLEq : normGapFuel 112 SixPartition32R11QRLRaw = SixPartition32R11QRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R11QRREq : normGapFuel 112 SixPartition32R11QRRRaw = SixPartition32R11QRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R11QREq : normGapFuel 113 SixPartition32R11QRRaw = SixPartition32R11QRVal := by
  change addLP (normGapFuel 112 SixPartition32R11QRLRaw) (normGapFuel 112 SixPartition32R11QRRRaw) = SixPartition32R11QRVal
  rw [SixPartition32R11QRLEq,SixPartition32R11QRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition32R11QEq : normGapFuel 114 SixPartition32R11QRaw = SixPartition32R11QVal := by
  change addLP (normGapFuel 113 SixPartition32R11QLRaw) (normGapFuel 113 SixPartition32R11QRRaw) = SixPartition32R11QVal
  rw [SixPartition32R11QLEq,SixPartition32R11QREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap32CompRow11 : normGapLP SixGap32Row11=normGapLP (compLP SixGap32CertRow11.1 SixGap32CertRow11.2) := by
  change normGapFuel 169 SixPartition32R11PRaw=normGapFuel 114 SixPartition32R11QRaw
  rw [SixPartition32R11PEq,SixPartition32R11QEq]
  rfl

def SixGap32UP : UPoly := [(0, SixGap32Row0),(1, SixGap32Row1),(2, SixGap32Row2),(3, SixGap32Row3),(4, SixGap32Row4),(5, SixGap32Row5),(6, SixGap32Row6),(7, SixGap32Row7),(8, SixGap32Row8),(9, SixGap32Row9),(10, SixGap32Row10),(11, SixGap32Row11)]
def SixGap32Cert : List CertRow := [SixGap32CertRow0, SixGap32CertRow1, SixGap32CertRow2, SixGap32CertRow3, SixGap32CertRow4, SixGap32CertRow5, SixGap32CertRow6, SixGap32CertRow7, SixGap32CertRow8, SixGap32CertRow9, SixGap32CertRow10, SixGap32CertRow11]
set_option maxRecDepth 8192 in
lemma SixGap32CompEq : normUP SixGap32UP = normCert SixGap32Cert := by
  change [normGapLP SixGap32Row0, normGapLP SixGap32Row1, normGapLP SixGap32Row2, normGapLP SixGap32Row3, normGapLP SixGap32Row4, normGapLP SixGap32Row5, normGapLP SixGap32Row6, normGapLP SixGap32Row7, normGapLP SixGap32Row8, normGapLP SixGap32Row9, normGapLP SixGap32Row10, normGapLP SixGap32Row11] =
    [normGapLP (compLP SixGap32CertRow0.1 SixGap32CertRow0.2), normGapLP (compLP SixGap32CertRow1.1 SixGap32CertRow1.2), normGapLP (compLP SixGap32CertRow2.1 SixGap32CertRow2.2), normGapLP (compLP SixGap32CertRow3.1 SixGap32CertRow3.2), normGapLP (compLP SixGap32CertRow4.1 SixGap32CertRow4.2), normGapLP (compLP SixGap32CertRow5.1 SixGap32CertRow5.2), normGapLP (compLP SixGap32CertRow6.1 SixGap32CertRow6.2), normGapLP (compLP SixGap32CertRow7.1 SixGap32CertRow7.2), normGapLP (compLP SixGap32CertRow8.1 SixGap32CertRow8.2), normGapLP (compLP SixGap32CertRow9.1 SixGap32CertRow9.2), normGapLP (compLP SixGap32CertRow10.1 SixGap32CertRow10.2), normGapLP (compLP SixGap32CertRow11.1 SixGap32CertRow11.2)]
  rw [SixGap32CompRow0, SixGap32CompRow1, SixGap32CompRow2, SixGap32CompRow3, SixGap32CompRow4, SixGap32CompRow5, SixGap32CompRow6, SixGap32CompRow7, SixGap32CompRow8, SixGap32CompRow9, SixGap32CompRow10, SixGap32CompRow11]
end Astra2.BenzenoidSix
end

section

namespace Astra2.BenzenoidSix
local instance BenzenoidSixDet32RootFactoredV1UPDec : DecidableEq UPoly := upDecEq
def SixDet32M (i k : Fin 11) : Entry :=
  match i.val, k.val with
  | 0, 0 => Entry.diag 2
  | 0, 1 => Entry.off (0, 0, 0, 0, 0, 0)
  | 0, 3 => Entry.off (0, -1, 0, 0, 0, 0)
  | 1, 0 => Entry.off (0, 0, 0, 0, 0, 0)
  | 1, 1 => Entry.diag 3
  | 1, 2 => Entry.off (0, 0, 0, 0, 0, 0)
  | 1, 3 => Entry.off (0, 0, 0, 0, 0, 0)
  | 1, 4 => Entry.off (-1, 0, 0, 0, 0, 0)
  | 2, 1 => Entry.off (0, 0, 0, 0, 0, 0)
  | 2, 2 => Entry.diag 2
  | 2, 4 => Entry.off (0, 0, 0, 0, 0, 0)
  | 2, 7 => Entry.off (0, 0, 0, 0, 0, 0)
  | 3, 0 => Entry.off (0, 1, 0, 0, 0, 0)
  | 3, 1 => Entry.off (0, 0, 0, 0, 0, 0)
  | 3, 3 => Entry.diag 3
  | 3, 4 => Entry.off (-1, 0, 0, 0, 0, 0)
  | 3, 5 => Entry.off (0, 0, 0, 0, -1, 0)
  | 4, 1 => Entry.off (1, 0, 0, 0, 0, 0)
  | 4, 2 => Entry.off (0, 0, 0, 0, 0, 0)
  | 4, 3 => Entry.off (1, 0, 0, 0, 0, 0)
  | 4, 4 => Entry.diag 3
  | 4, 5 => Entry.off (0, 0, 0, 0, 0, 0)
  | 4, 7 => Entry.off (0, 0, 0, 0, 0, 0)
  | 4, 9 => Entry.off (0, 0, 0, -1, 0, 0)
  | 5, 3 => Entry.off (0, 0, 0, 0, 1, 0)
  | 5, 4 => Entry.off (0, 0, 0, 0, 0, 0)
  | 5, 5 => Entry.diag 2
  | 5, 9 => Entry.off (0, 0, 0, -1, 0, 0)
  | 6, 6 => Entry.diag 2
  | 6, 7 => Entry.off (0, 0, 0, 0, 0, 0)
  | 6, 8 => Entry.off (0, 0, -1, 0, 0, 0)
  | 7, 2 => Entry.off (0, 0, 0, 0, 0, 0)
  | 7, 4 => Entry.off (0, 0, 0, 0, 0, 0)
  | 7, 6 => Entry.off (0, 0, 0, 0, 0, 0)
  | 7, 7 => Entry.diag 3
  | 7, 8 => Entry.off (0, 0, 0, 0, 0, 0)
  | 7, 9 => Entry.off (0, 0, 0, 0, 0, 0)
  | 8, 6 => Entry.off (0, 0, 1, 0, 0, 0)
  | 8, 7 => Entry.off (0, 0, 0, 0, 0, 0)
  | 8, 8 => Entry.diag 3
  | 8, 9 => Entry.off (0, 0, 0, 0, 0, 0)
  | 8, 10 => Entry.off (0, 0, 0, 0, 0, 0)
  | 9, 4 => Entry.off (0, 0, 0, 1, 0, 0)
  | 9, 5 => Entry.off (0, 0, 0, 1, 0, 0)
  | 9, 7 => Entry.off (0, 0, 0, 0, 0, 0)
  | 9, 8 => Entry.off (0, 0, 0, 0, 0, 0)
  | 9, 9 => Entry.diag 3
  | 9, 10 => Entry.off (0, 0, 0, 0, 0, -1)
  | 10, 8 => Entry.off (0, 0, 0, 0, 0, 0)
  | 10, 9 => Entry.off (0, 0, 0, 0, 0, 1)
  | 10, 10 => Entry.diag 2
  | _, _ => Entry.zero
def SixDet32UP : UPoly := SixGap32UP
def SixDet32S7_6_7_9_10Val : UPoly := [(1,[(-1,(0,0,-1,0,0,0))]),(2,[(-8,(0,0,-1,0,0,0)),(1,(0,0,0,0,0,0))]),(3,[(-19,(0,0,-1,0,0,0)),(4,(0,0,0,0,0,0))]),(4,[(-13,(0,0,-1,0,0,0)),(1,(0,0,0,0,0,-1)),(3,(0,0,0,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S7_6_7_9_10 : detFuel 4 SixDet32M [6, 7, 9, 10] 7 = SixDet32S7_6_7_9_10Val := by
  all_goals decide +kernel

def SixDet32S7_6_8_9_10Val : UPoly := [(1,[(1,(0,0,0,0,0,0))]),(2,[(-1,(0,0,-1,0,0,0)),(8,(0,0,0,0,0,0))]),(3,[(-4,(0,0,-1,0,0,0)),(18,(0,0,0,0,0,0))]),(4,[(-3,(0,0,-1,0,0,0)),(-1,(0,0,-1,0,0,1)),(1,(0,0,0,0,0,-1)),(10,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S7_6_8_9_10 : detFuel 4 SixDet32M [6, 8, 9, 10] 7 = SixDet32S7_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet32S7_7_8_9_10Val : UPoly := [(0,[(1,(0,0,0,0,0,0))]),(1,[(11,(0,0,0,0,0,0))]),(2,[(40,(0,0,0,0,0,0))]),(3,[(1,(0,0,0,0,0,-1)),(56,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1))]),(4,[(2,(0,0,0,0,0,-1)),(24,(0,0,0,0,0,0)),(2,(0,0,0,0,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S7_7_8_9_10 : detFuel 4 SixDet32M [7, 8, 9, 10] 7 = SixDet32S7_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet32S6_3_4_6_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S6_3_4_6_8_10 : detFuel 5 SixDet32M [3, 4, 6, 8, 10] 6 = SixDet32S6_3_4_6_8_10Val := by
  all_goals decide +kernel

def SixDet32S6_3_6_7_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S6_3_6_7_8_10 : detFuel 5 SixDet32M [3, 6, 7, 8, 10] 6 = SixDet32S6_3_6_7_8_10Val := by
  all_goals decide +kernel

def SixDet32S6_3_6_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S6_3_6_8_9_10 : detFuel 5 SixDet32M [3, 6, 8, 9, 10] 6 = SixDet32S6_3_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet32S6_4_5_6_8_10Val : UPoly := [(2,[(-1,(0,0,0,-1,0,0))]),(3,[(-7,(0,0,0,-1,0,0))]),(4,[(-14,(0,0,0,-1,0,0))]),(5,[(-8,(0,0,0,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S6_4_5_6_8_10 : detFuel 5 SixDet32M [4, 5, 6, 8, 10] 6 = SixDet32S6_4_5_6_8_10Val := by
  all_goals decide +kernel

def SixDet32S6_4_6_7_8_10Val : UPoly := [(1,[(-1,(0,0,0,-1,0,0))]),(2,[(-10,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,0))]),(3,[(-33,(0,0,0,-1,0,0)),(6,(0,0,0,0,0,0))]),(4,[(-1,(0,0,-1,-1,0,0)),(1,(0,0,-1,0,0,0)),(-41,(0,0,0,-1,0,0)),(10,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(-1,(0,0,1,-1,0,0))]),(5,[(-2,(0,0,-1,-1,0,0)),(2,(0,0,-1,0,0,0)),(-1,(0,0,-1,0,0,1)),(-15,(0,0,0,-1,0,0)),(4,(0,0,0,0,0,0)),(2,(0,0,0,0,0,1)),(-2,(0,0,1,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S6_4_6_7_8_10 : detFuel 5 SixDet32M [4, 6, 7, 8, 10] 6 = SixDet32S6_4_6_7_8_10Val := by
  all_goals decide +kernel

def SixDet32S6_4_6_8_9_10Val : UPoly := [(1,[(-1,(0,0,0,0,0,0))]),(2,[(1,(0,0,0,-1,0,0)),(-10,(0,0,0,0,0,0))]),(3,[(6,(0,0,0,-1,0,0)),(-33,(0,0,0,0,0,0))]),(4,[(1,(0,0,0,-1,0,-1)),(10,(0,0,0,-1,0,0)),(-1,(0,0,0,0,0,-1)),(-41,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(1,(0,0,1,-1,0,0))]),(5,[(2,(0,0,0,-1,0,-1)),(4,(0,0,0,-1,0,0)),(-2,(0,0,0,0,0,-1)),(-15,(0,0,0,0,0,0)),(-2,(0,0,0,0,0,1)),(-1,(0,0,1,-1,0,-1)),(2,(0,0,1,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S6_4_6_8_9_10 : detFuel 5 SixDet32M [4, 6, 8, 9, 10] 6 = SixDet32S6_4_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet32S6_5_6_7_8_10Val : UPoly := [(1,[(-1,(0,0,0,-1,0,0))]),(2,[(-10,(0,0,0,-1,0,0))]),(3,[(-33,(0,0,0,-1,0,0))]),(4,[(-1,(0,0,-1,-1,0,0)),(-41,(0,0,0,-1,0,0)),(-1,(0,0,1,-1,0,0))]),(5,[(-2,(0,0,-1,-1,0,0)),(-15,(0,0,0,-1,0,0)),(-2,(0,0,1,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S6_5_6_7_8_10 : detFuel 5 SixDet32M [5, 6, 7, 8, 10] 6 = SixDet32S6_5_6_7_8_10Val := by
  all_goals decide +kernel

def SixDet32S6_5_6_8_9_10Val : UPoly := [(2,[(1,(0,0,0,-1,0,0))]),(3,[(6,(0,0,0,-1,0,0))]),(4,[(1,(0,0,0,-1,0,-1)),(10,(0,0,0,-1,0,0)),(1,(0,0,1,-1,0,0))]),(5,[(2,(0,0,0,-1,0,-1)),(4,(0,0,0,-1,0,0)),(-1,(0,0,1,-1,0,-1)),(2,(0,0,1,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S6_5_6_8_9_10 : detFuel 5 SixDet32M [5, 6, 8, 9, 10] 6 = SixDet32S6_5_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet32S6_6_7_8_9_10Val : UPoly := [(0,[(1,(0,0,0,0,0,0))]),(1,[(13,(0,0,0,0,0,0))]),(2,[(60,(0,0,0,0,0,0))]),(3,[(1,(0,0,-1,0,0,0)),(1,(0,0,0,0,0,-1)),(120,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(1,(0,0,1,0,0,0))]),(4,[(4,(0,0,-1,0,0,0)),(4,(0,0,0,0,0,-1)),(99,(0,0,0,0,0,0)),(4,(0,0,0,0,0,1)),(4,(0,0,1,0,0,0))]),(5,[(3,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(3,(0,0,0,0,0,-1)),(25,(0,0,0,0,0,0)),(3,(0,0,0,0,0,1)),(1,(0,0,1,0,0,-1)),(3,(0,0,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S6_6_7_8_9_10 : detFuel 5 SixDet32M [6, 7, 8, 9, 10] 6 = SixDet32S6_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.diag 2) (detFuel 4 SixDet32M [7, 8, 9, 10] 7)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 4 SixDet32M [6, 8, 9, 10] 7))) (addUP (mulEntry (Entry.off (0, 0, 1, 0, 0, 0)) (detFuel 4 SixDet32M [6, 7, 9, 10] 7)) ([]))) = SixDet32S6_6_7_8_9_10Val
  rw [SixDet32S7_7_8_9_10, SixDet32S7_6_8_9_10, SixDet32S7_6_7_9_10]
  all_goals decide +kernel

def SixDet32S5_0_3_4_6_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S5_0_3_4_6_8_10 : detFuel 6 SixDet32M [0, 3, 4, 6, 8, 10] 5 = SixDet32S5_0_3_4_6_8_10Val := by
  all_goals decide +kernel

def SixDet32S5_0_3_6_7_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S5_0_3_6_7_8_10 : detFuel 6 SixDet32M [0, 3, 6, 7, 8, 10] 5 = SixDet32S5_0_3_6_7_8_10Val := by
  all_goals decide +kernel

def SixDet32S5_0_3_6_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S5_0_3_6_8_9_10 : detFuel 6 SixDet32M [0, 3, 6, 8, 9, 10] 5 = SixDet32S5_0_3_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet32S5_0_4_5_6_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S5_0_4_5_6_8_10 : detFuel 6 SixDet32M [0, 4, 5, 6, 8, 10] 5 = SixDet32S5_0_4_5_6_8_10Val := by
  all_goals decide +kernel

def SixDet32S5_0_4_6_7_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S5_0_4_6_7_8_10 : detFuel 6 SixDet32M [0, 4, 6, 7, 8, 10] 5 = SixDet32S5_0_4_6_7_8_10Val := by
  all_goals decide +kernel

def SixDet32S5_0_4_6_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S5_0_4_6_8_9_10 : detFuel 6 SixDet32M [0, 4, 6, 8, 9, 10] 5 = SixDet32S5_0_4_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet32S5_0_5_6_7_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S5_0_5_6_7_8_10 : detFuel 6 SixDet32M [0, 5, 6, 7, 8, 10] 5 = SixDet32S5_0_5_6_7_8_10Val := by
  all_goals decide +kernel

def SixDet32S5_0_5_6_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S5_0_5_6_8_9_10 : detFuel 6 SixDet32M [0, 5, 6, 8, 9, 10] 5 = SixDet32S5_0_5_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet32S5_0_6_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S5_0_6_7_8_9_10 : detFuel 6 SixDet32M [0, 6, 7, 8, 9, 10] 5 = SixDet32S5_0_6_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet32S5_1_2_3_6_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S5_1_2_3_6_8_10 : detFuel 6 SixDet32M [1, 2, 3, 6, 8, 10] 5 = SixDet32S5_1_2_3_6_8_10Val := by
  all_goals decide +kernel

def SixDet32S5_1_2_4_6_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S5_1_2_4_6_8_10 : detFuel 6 SixDet32M [1, 2, 4, 6, 8, 10] 5 = SixDet32S5_1_2_4_6_8_10Val := by
  all_goals decide +kernel

def SixDet32S5_1_2_5_6_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S5_1_2_5_6_8_10 : detFuel 6 SixDet32M [1, 2, 5, 6, 8, 10] 5 = SixDet32S5_1_2_5_6_8_10Val := by
  all_goals decide +kernel

def SixDet32S5_1_2_6_7_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S5_1_2_6_7_8_10 : detFuel 6 SixDet32M [1, 2, 6, 7, 8, 10] 5 = SixDet32S5_1_2_6_7_8_10Val := by
  all_goals decide +kernel

def SixDet32S5_1_2_6_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S5_1_2_6_8_9_10 : detFuel 6 SixDet32M [1, 2, 6, 8, 9, 10] 5 = SixDet32S5_1_2_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet32S5_1_3_4_6_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S5_1_3_4_6_8_10 : detFuel 6 SixDet32M [1, 3, 4, 6, 8, 10] 5 = SixDet32S5_1_3_4_6_8_10Val := by
  all_goals decide +kernel

def SixDet32S5_1_3_5_6_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S5_1_3_5_6_8_10 : detFuel 6 SixDet32M [1, 3, 5, 6, 8, 10] 5 = SixDet32S5_1_3_5_6_8_10Val := by
  all_goals decide +kernel

def SixDet32S5_1_3_6_7_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S5_1_3_6_7_8_10 : detFuel 6 SixDet32M [1, 3, 6, 7, 8, 10] 5 = SixDet32S5_1_3_6_7_8_10Val := by
  all_goals decide +kernel

def SixDet32S5_1_3_6_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S5_1_3_6_8_9_10 : detFuel 6 SixDet32M [1, 3, 6, 8, 9, 10] 5 = SixDet32S5_1_3_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet32S5_1_4_5_6_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S5_1_4_5_6_8_10 : detFuel 6 SixDet32M [1, 4, 5, 6, 8, 10] 5 = SixDet32S5_1_4_5_6_8_10Val := by
  all_goals decide +kernel

def SixDet32S5_1_4_6_7_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S5_1_4_6_7_8_10 : detFuel 6 SixDet32M [1, 4, 6, 7, 8, 10] 5 = SixDet32S5_1_4_6_7_8_10Val := by
  all_goals decide +kernel

def SixDet32S5_1_4_6_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S5_1_4_6_8_9_10 : detFuel 6 SixDet32M [1, 4, 6, 8, 9, 10] 5 = SixDet32S5_1_4_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet32S5_1_5_6_7_8_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S5_1_5_6_7_8_10 : detFuel 6 SixDet32M [1, 5, 6, 7, 8, 10] 5 = SixDet32S5_1_5_6_7_8_10Val := by
  all_goals decide +kernel

def SixDet32S5_1_5_6_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S5_1_5_6_8_9_10 : detFuel 6 SixDet32M [1, 5, 6, 8, 9, 10] 5 = SixDet32S5_1_5_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet32S5_1_6_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S5_1_6_7_8_9_10 : detFuel 6 SixDet32M [1, 6, 7, 8, 9, 10] 5 = SixDet32S5_1_6_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet32S5_2_3_4_6_8_10Val : UPoly := [(3,[(1,(0,0,0,-1,-1,0))]),(4,[(7,(0,0,0,-1,-1,0))]),(5,[(14,(0,0,0,-1,-1,0))]),(6,[(8,(0,0,0,-1,-1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S5_2_3_4_6_8_10 : detFuel 6 SixDet32M [2, 3, 4, 6, 8, 10] 5 = SixDet32S5_2_3_4_6_8_10Val := by
  all_goals decide +kernel

def SixDet32S5_2_3_5_6_8_10Val : UPoly := [(3,[(1,(0,0,0,-1,-1,0))]),(4,[(7,(0,0,0,-1,-1,0))]),(5,[(14,(0,0,0,-1,-1,0))]),(6,[(8,(0,0,0,-1,-1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S5_2_3_5_6_8_10 : detFuel 6 SixDet32M [2, 3, 5, 6, 8, 10] 5 = SixDet32S5_2_3_5_6_8_10Val := by
  all_goals decide +kernel

def SixDet32S5_2_3_6_7_8_10Val : UPoly := [(3,[(-1,(0,0,0,0,-1,0))]),(4,[(-6,(0,0,0,0,-1,0))]),(5,[(-1,(0,0,-1,0,-1,0)),(-10,(0,0,0,0,-1,0)),(-1,(0,0,0,0,-1,1))]),(6,[(-2,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,-1,1)),(-4,(0,0,0,0,-1,0)),(-2,(0,0,0,0,-1,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S5_2_3_6_7_8_10 : detFuel 6 SixDet32M [2, 3, 6, 7, 8, 10] 5 = SixDet32S5_2_3_6_7_8_10Val := by
  all_goals decide +kernel

def SixDet32S5_2_3_6_8_9_10Val : UPoly := [(2,[(1,(0,0,0,0,-1,0))]),(3,[(10,(0,0,0,0,-1,0))]),(4,[(33,(0,0,0,0,-1,0))]),(5,[(1,(0,0,0,0,-1,-1)),(41,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1))]),(6,[(2,(0,0,0,0,-1,-1)),(15,(0,0,0,0,-1,0)),(2,(0,0,0,0,-1,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S5_2_3_6_8_9_10 : detFuel 6 SixDet32M [2, 3, 6, 8, 9, 10] 5 = SixDet32S5_2_3_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet32S5_2_4_5_6_8_10Val : UPoly := [(2,[(-1,(0,0,0,-1,0,0))]),(3,[(-8,(0,0,0,-1,0,0))]),(4,[(-21,(0,0,0,-1,0,0))]),(5,[(-22,(0,0,0,-1,0,0))]),(6,[(-8,(0,0,0,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S5_2_4_5_6_8_10 : detFuel 6 SixDet32M [2, 4, 5, 6, 8, 10] 5 = SixDet32S5_2_4_5_6_8_10Val := by
  all_goals decide +kernel

def SixDet32S5_2_4_6_7_8_10Val : UPoly := [(3,[(-1,(0,0,0,0,0,0))]),(4,[(-6,(0,0,0,0,0,0))]),(5,[(-1,(0,0,-1,0,0,0)),(-10,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1))]),(6,[(-2,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(-4,(0,0,0,0,0,0)),(-2,(0,0,0,0,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S5_2_4_6_7_8_10 : detFuel 6 SixDet32M [2, 4, 6, 7, 8, 10] 5 = SixDet32S5_2_4_6_7_8_10Val := by
  all_goals decide +kernel

def SixDet32S5_2_4_6_8_9_10Val : UPoly := [(2,[(1,(0,0,0,0,0,0))]),(3,[(9,(0,0,0,0,0,0))]),(4,[(26,(0,0,0,0,0,0))]),(5,[(1,(0,0,0,0,0,-1)),(27,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1))]),(6,[(2,(0,0,0,0,0,-1)),(7,(0,0,0,0,0,0)),(2,(0,0,0,0,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S5_2_4_6_8_9_10 : detFuel 6 SixDet32M [2, 4, 6, 8, 9, 10] 5 = SixDet32S5_2_4_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet32S5_2_5_6_7_8_10Val : UPoly := [(2,[(-1,(0,0,0,0,0,0))]),(3,[(-8,(0,0,0,0,0,0))]),(4,[(-1,(0,0,-1,0,0,0)),(-22,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1))]),(5,[(-4,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(-24,(0,0,0,0,0,0)),(-4,(0,0,0,0,0,1))]),(6,[(-4,(0,0,-1,0,0,0)),(2,(0,0,-1,0,0,1)),(-8,(0,0,0,0,0,0)),(-4,(0,0,0,0,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S5_2_5_6_7_8_10 : detFuel 6 SixDet32M [2, 5, 6, 7, 8, 10] 5 = SixDet32S5_2_5_6_7_8_10Val := by
  all_goals decide +kernel

def SixDet32S5_2_5_6_8_9_10Val : UPoly := [(1,[(1,(0,0,0,0,0,0))]),(2,[(12,(0,0,0,0,0,0))]),(3,[(52,(0,0,0,0,0,0))]),(4,[(1,(0,0,0,0,0,-1)),(100,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1))]),(5,[(4,(0,0,0,0,0,-1)),(83,(0,0,0,0,0,0)),(4,(0,0,0,0,0,1))]),(6,[(4,(0,0,0,0,0,-1)),(22,(0,0,0,0,0,0)),(4,(0,0,0,0,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S5_2_5_6_8_9_10 : detFuel 6 SixDet32M [2, 5, 6, 8, 9, 10] 5 = SixDet32S5_2_5_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet32S5_2_6_7_8_9_10Val : UPoly := [(3,[(1,(0,0,0,1,0,0))]),(4,[(6,(0,0,0,1,0,0))]),(5,[(1,(0,0,-1,1,0,0)),(10,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1))]),(6,[(2,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,0,1)),(4,(0,0,0,1,0,0)),(2,(0,0,0,1,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S5_2_6_7_8_9_10 : detFuel 6 SixDet32M [2, 6, 7, 8, 9, 10] 5 = SixDet32S5_2_6_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet32S5_3_4_5_6_8_10Val : UPoly := [(3,[(-1,(0,0,0,-1,-1,0))]),(4,[(-7,(0,0,0,-1,-1,0))]),(5,[(-14,(0,0,0,-1,-1,0))]),(6,[(-8,(0,0,0,-1,-1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S5_3_4_5_6_8_10 : detFuel 6 SixDet32M [3, 4, 5, 6, 8, 10] 5 = SixDet32S5_3_4_5_6_8_10Val := by
  all_goals decide +kernel

def SixDet32S5_3_4_6_7_8_10Val : UPoly := [(2,[(-1,(0,0,0,-1,-1,0))]),(3,[(-10,(0,0,0,-1,-1,0)),(1,(0,0,0,0,-1,0))]),(4,[(-33,(0,0,0,-1,-1,0)),(6,(0,0,0,0,-1,0))]),(5,[(-1,(0,0,-1,-1,-1,0)),(1,(0,0,-1,0,-1,0)),(-41,(0,0,0,-1,-1,0)),(10,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1)),(-1,(0,0,1,-1,-1,0))]),(6,[(-2,(0,0,-1,-1,-1,0)),(2,(0,0,-1,0,-1,0)),(-1,(0,0,-1,0,-1,1)),(-15,(0,0,0,-1,-1,0)),(4,(0,0,0,0,-1,0)),(2,(0,0,0,0,-1,1)),(-2,(0,0,1,-1,-1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S5_3_4_6_7_8_10 : detFuel 6 SixDet32M [3, 4, 6, 7, 8, 10] 5 = SixDet32S5_3_4_6_7_8_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 5 SixDet32M [4, 6, 7, 8, 10] 6)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet32M [3, 6, 7, 8, 10] 6))) ([])) = SixDet32S5_3_4_6_7_8_10Val
  rw [SixDet32S6_4_6_7_8_10, SixDet32S6_3_6_7_8_10]
  all_goals decide +kernel

def SixDet32S5_3_4_6_8_9_10Val : UPoly := [(2,[(-1,(0,0,0,0,-1,0))]),(3,[(1,(0,0,0,-1,-1,0)),(-10,(0,0,0,0,-1,0))]),(4,[(6,(0,0,0,-1,-1,0)),(-33,(0,0,0,0,-1,0))]),(5,[(1,(0,0,0,-1,-1,-1)),(10,(0,0,0,-1,-1,0)),(-1,(0,0,0,0,-1,-1)),(-41,(0,0,0,0,-1,0)),(-1,(0,0,0,0,-1,1)),(1,(0,0,1,-1,-1,0))]),(6,[(2,(0,0,0,-1,-1,-1)),(4,(0,0,0,-1,-1,0)),(-2,(0,0,0,0,-1,-1)),(-15,(0,0,0,0,-1,0)),(-2,(0,0,0,0,-1,1)),(-1,(0,0,1,-1,-1,-1)),(2,(0,0,1,-1,-1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S5_3_4_6_8_9_10 : detFuel 6 SixDet32M [3, 4, 6, 8, 9, 10] 5 = SixDet32S5_3_4_6_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 5 SixDet32M [4, 6, 8, 9, 10] 6)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet32M [3, 6, 8, 9, 10] 6))) (addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 5 SixDet32M [3, 4, 6, 8, 10] 6)) ([]))) = SixDet32S5_3_4_6_8_9_10Val
  rw [SixDet32S6_4_6_8_9_10, SixDet32S6_3_6_8_9_10, SixDet32S6_3_4_6_8_10]
  all_goals decide +kernel

def SixDet32S5_3_5_6_7_8_10Val : UPoly := [(2,[(-1,(0,0,0,-1,-1,0))]),(3,[(-10,(0,0,0,-1,-1,0))]),(4,[(-33,(0,0,0,-1,-1,0))]),(5,[(-1,(0,0,-1,-1,-1,0)),(-41,(0,0,0,-1,-1,0)),(-1,(0,0,1,-1,-1,0))]),(6,[(-2,(0,0,-1,-1,-1,0)),(-15,(0,0,0,-1,-1,0)),(-2,(0,0,1,-1,-1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S5_3_5_6_7_8_10 : detFuel 6 SixDet32M [3, 5, 6, 7, 8, 10] 5 = SixDet32S5_3_5_6_7_8_10Val := by
  all_goals decide +kernel

def SixDet32S5_3_5_6_8_9_10Val : UPoly := [(3,[(1,(0,0,0,-1,-1,0))]),(4,[(6,(0,0,0,-1,-1,0))]),(5,[(1,(0,0,0,-1,-1,-1)),(10,(0,0,0,-1,-1,0)),(1,(0,0,1,-1,-1,0))]),(6,[(2,(0,0,0,-1,-1,-1)),(4,(0,0,0,-1,-1,0)),(-1,(0,0,1,-1,-1,-1)),(2,(0,0,1,-1,-1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S5_3_5_6_8_9_10 : detFuel 6 SixDet32M [3, 5, 6, 8, 9, 10] 5 = SixDet32S5_3_5_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet32S5_3_6_7_8_9_10Val : UPoly := [(1,[(1,(0,0,0,0,-1,0))]),(2,[(13,(0,0,0,0,-1,0))]),(3,[(60,(0,0,0,0,-1,0))]),(4,[(1,(0,0,-1,0,-1,0)),(1,(0,0,0,0,-1,-1)),(120,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1)),(1,(0,0,1,0,-1,0))]),(5,[(4,(0,0,-1,0,-1,0)),(4,(0,0,0,0,-1,-1)),(99,(0,0,0,0,-1,0)),(4,(0,0,0,0,-1,1)),(4,(0,0,1,0,-1,0))]),(6,[(3,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,-1,1)),(3,(0,0,0,0,-1,-1)),(25,(0,0,0,0,-1,0)),(3,(0,0,0,0,-1,1)),(1,(0,0,1,0,-1,-1)),(3,(0,0,1,0,-1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S5_3_6_7_8_9_10 : detFuel 6 SixDet32M [3, 6, 7, 8, 9, 10] 5 = SixDet32S5_3_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 5 SixDet32M [6, 7, 8, 9, 10] 6)) (addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 5 SixDet32M [3, 6, 7, 8, 10] 6)) ([])) = SixDet32S5_3_6_7_8_9_10Val
  rw [SixDet32S6_6_7_8_9_10, SixDet32S6_3_6_7_8_10]
  all_goals decide +kernel

def SixDet32S5_4_5_6_7_8_10Val : UPoly := [(1,[(1,(0,0,0,-1,0,0))]),(2,[(11,(0,0,0,-1,0,0)),(-1,(0,0,0,0,0,0))]),(3,[(43,(0,0,0,-1,0,0)),(-8,(0,0,0,0,0,0))]),(4,[(1,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,0,0)),(74,(0,0,0,-1,0,0)),(-22,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(1,(0,0,1,-1,0,0))]),(5,[(3,(0,0,-1,-1,0,0)),(-4,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(56,(0,0,0,-1,0,0)),(-24,(0,0,0,0,0,0)),(-4,(0,0,0,0,0,1)),(3,(0,0,1,-1,0,0))]),(6,[(2,(0,0,-1,-1,0,0)),(-4,(0,0,-1,0,0,0)),(2,(0,0,-1,0,0,1)),(15,(0,0,0,-1,0,0)),(-8,(0,0,0,0,0,0)),(-4,(0,0,0,0,0,1)),(2,(0,0,1,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S5_4_5_6_7_8_10 : detFuel 6 SixDet32M [4, 5, 6, 7, 8, 10] 5 = SixDet32S5_4_5_6_7_8_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet32M [5, 6, 7, 8, 10] 6)) (addUP (negUP (mulEntry (Entry.diag 2) (detFuel 5 SixDet32M [4, 6, 7, 8, 10] 6))) ([])) = SixDet32S5_4_5_6_7_8_10Val
  rw [SixDet32S6_5_6_7_8_10, SixDet32S6_4_6_7_8_10]
  all_goals decide +kernel

def SixDet32S5_4_5_6_8_9_10Val : UPoly := [(1,[(1,(0,0,0,0,0,0))]),(2,[(-1,(0,0,0,-1,0,0)),(12,(0,0,0,0,0,0))]),(3,[(-7,(0,0,0,-1,0,0)),(52,(0,0,0,0,0,0))]),(4,[(-1,(0,0,0,-1,0,-1)),(-16,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,-1)),(100,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(-1,(0,0,1,-1,0,0))]),(5,[(-3,(0,0,0,-1,0,-1)),(-14,(0,0,0,-1,0,0)),(4,(0,0,0,0,0,-1)),(83,(0,0,0,0,0,0)),(4,(0,0,0,0,0,1)),(1,(0,0,1,-1,0,-1)),(-3,(0,0,1,-1,0,0))]),(6,[(-2,(0,0,0,-1,0,-1)),(-4,(0,0,0,-1,0,0)),(4,(0,0,0,0,0,-1)),(22,(0,0,0,0,0,0)),(4,(0,0,0,0,0,1)),(1,(0,0,1,-1,0,-1)),(-2,(0,0,1,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S5_4_5_6_8_9_10 : detFuel 6 SixDet32M [4, 5, 6, 8, 9, 10] 5 = SixDet32S5_4_5_6_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet32M [5, 6, 8, 9, 10] 6)) (addUP (negUP (mulEntry (Entry.diag 2) (detFuel 5 SixDet32M [4, 6, 8, 9, 10] 6))) (addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 5 SixDet32M [4, 5, 6, 8, 10] 6)) ([]))) = SixDet32S5_4_5_6_8_9_10Val
  rw [SixDet32S6_5_6_8_9_10, SixDet32S6_4_6_8_9_10, SixDet32S6_4_5_6_8_10]
  all_goals decide +kernel

def SixDet32S5_4_6_7_8_9_10Val : UPoly := [(1,[(1,(0,0,0,0,0,0))]),(2,[(12,(0,0,0,0,0,0))]),(3,[(50,(0,0,0,0,0,0)),(1,(0,0,0,1,0,0))]),(4,[(1,(0,0,-1,0,0,0)),(1,(0,0,0,0,0,-1)),(87,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(6,(0,0,0,1,0,0)),(1,(0,0,1,0,0,0))]),(5,[(3,(0,0,-1,0,0,0)),(1,(0,0,-1,1,0,0)),(4,(0,0,0,0,0,-1)),(58,(0,0,0,0,0,0)),(4,(0,0,0,0,0,1)),(10,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(3,(0,0,1,0,0,0))]),(6,[(1,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(2,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,0,1)),(3,(0,0,0,0,0,-1)),(10,(0,0,0,0,0,0)),(3,(0,0,0,0,0,1)),(4,(0,0,0,1,0,0)),(2,(0,0,0,1,0,1)),(1,(0,0,1,0,0,-1)),(1,(0,0,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S5_4_6_7_8_9_10 : detFuel 6 SixDet32M [4, 6, 7, 8, 9, 10] 5 = SixDet32S5_4_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet32M [6, 7, 8, 9, 10] 6)) (addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 5 SixDet32M [4, 6, 7, 8, 10] 6)) ([])) = SixDet32S5_4_6_7_8_9_10Val
  rw [SixDet32S6_6_7_8_9_10, SixDet32S6_4_6_7_8_10]
  all_goals decide +kernel

def SixDet32S5_5_6_7_8_9_10Val : UPoly := [(0,[(1,(0,0,0,0,0,0))]),(1,[(15,(0,0,0,0,0,0))]),(2,[(85,(0,0,0,0,0,0))]),(3,[(1,(0,0,-1,0,0,0)),(1,(0,0,0,0,0,-1)),(230,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(1,(0,0,1,0,0,0))]),(4,[(6,(0,0,-1,0,0,0)),(6,(0,0,0,0,0,-1)),(306,(0,0,0,0,0,0)),(6,(0,0,0,0,0,1)),(6,(0,0,1,0,0,0))]),(5,[(10,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(11,(0,0,0,0,0,-1)),(182,(0,0,0,0,0,0)),(11,(0,0,0,0,0,1)),(1,(0,0,1,0,0,-1)),(10,(0,0,1,0,0,0))]),(6,[(4,(0,0,-1,0,0,0)),(2,(0,0,-1,0,0,1)),(6,(0,0,0,0,0,-1)),(35,(0,0,0,0,0,0)),(6,(0,0,0,0,0,1)),(2,(0,0,1,0,0,-1)),(4,(0,0,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S5_5_6_7_8_9_10 : detFuel 6 SixDet32M [5, 6, 7, 8, 9, 10] 5 = SixDet32S5_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.diag 2) (detFuel 5 SixDet32M [6, 7, 8, 9, 10] 6)) (addUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 5 SixDet32M [5, 6, 7, 8, 10] 6)) ([])) = SixDet32S5_5_6_7_8_9_10Val
  rw [SixDet32S6_6_7_8_9_10, SixDet32S6_5_6_7_8_10]
  all_goals decide +kernel

def SixDet32S4_0_1_2_6_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S4_0_1_2_6_8_9_10 : detFuel 7 SixDet32M [0, 1, 2, 6, 8, 9, 10] 4 = SixDet32S4_0_1_2_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet32S4_0_1_4_6_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S4_0_1_4_6_8_9_10 : detFuel 7 SixDet32M [0, 1, 4, 6, 8, 9, 10] 4 = SixDet32S4_0_1_4_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet32S4_0_1_5_6_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S4_0_1_5_6_8_9_10 : detFuel 7 SixDet32M [0, 1, 5, 6, 8, 9, 10] 4 = SixDet32S4_0_1_5_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet32S4_0_1_6_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S4_0_1_6_7_8_9_10 : detFuel 7 SixDet32M [0, 1, 6, 7, 8, 9, 10] 4 = SixDet32S4_0_1_6_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet32S4_0_2_3_6_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S4_0_2_3_6_8_9_10 : detFuel 7 SixDet32M [0, 2, 3, 6, 8, 9, 10] 4 = SixDet32S4_0_2_3_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet32S4_0_2_4_6_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S4_0_2_4_6_8_9_10 : detFuel 7 SixDet32M [0, 2, 4, 6, 8, 9, 10] 4 = SixDet32S4_0_2_4_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet32S4_0_2_5_6_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S4_0_2_5_6_8_9_10 : detFuel 7 SixDet32M [0, 2, 5, 6, 8, 9, 10] 4 = SixDet32S4_0_2_5_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet32S4_0_2_6_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S4_0_2_6_7_8_9_10 : detFuel 7 SixDet32M [0, 2, 6, 7, 8, 9, 10] 4 = SixDet32S4_0_2_6_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet32S4_0_3_4_6_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S4_0_3_4_6_8_9_10 : detFuel 7 SixDet32M [0, 3, 4, 6, 8, 9, 10] 4 = SixDet32S4_0_3_4_6_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [0, 4, 6, 8, 9, 10] 5))) (addUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet32M [0, 3, 6, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet32M [0, 3, 4, 6, 8, 10] 5))) ([]))) = SixDet32S4_0_3_4_6_8_9_10Val
  rw [SixDet32S5_0_4_6_8_9_10, SixDet32S5_0_3_6_8_9_10, SixDet32S5_0_3_4_6_8_10]
  all_goals decide +kernel

def SixDet32S4_0_3_5_6_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S4_0_3_5_6_8_9_10 : detFuel 7 SixDet32M [0, 3, 5, 6, 8, 9, 10] 4 = SixDet32S4_0_3_5_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet32S4_0_3_6_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S4_0_3_6_7_8_9_10 : detFuel 7 SixDet32M [0, 3, 6, 7, 8, 9, 10] 4 = SixDet32S4_0_3_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [0, 6, 7, 8, 9, 10] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [0, 3, 6, 8, 9, 10] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet32M [0, 3, 6, 7, 8, 10] 5))) ([]))) = SixDet32S4_0_3_6_7_8_9_10Val
  rw [SixDet32S5_0_6_7_8_9_10, SixDet32S5_0_3_6_8_9_10, SixDet32S5_0_3_6_7_8_10]
  all_goals decide +kernel

def SixDet32S4_0_4_5_6_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S4_0_4_5_6_8_9_10 : detFuel 7 SixDet32M [0, 4, 5, 6, 8, 9, 10] 4 = SixDet32S4_0_4_5_6_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet32M [0, 5, 6, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [0, 4, 6, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet32M [0, 4, 5, 6, 8, 10] 5))) ([]))) = SixDet32S4_0_4_5_6_8_9_10Val
  rw [SixDet32S5_0_5_6_8_9_10, SixDet32S5_0_4_6_8_9_10, SixDet32S5_0_4_5_6_8_10]
  all_goals decide +kernel

def SixDet32S4_0_4_6_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S4_0_4_6_7_8_9_10 : detFuel 7 SixDet32M [0, 4, 6, 7, 8, 9, 10] 4 = SixDet32S4_0_4_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet32M [0, 6, 7, 8, 9, 10] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [0, 4, 6, 8, 9, 10] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet32M [0, 4, 6, 7, 8, 10] 5))) ([]))) = SixDet32S4_0_4_6_7_8_9_10Val
  rw [SixDet32S5_0_6_7_8_9_10, SixDet32S5_0_4_6_8_9_10, SixDet32S5_0_4_6_7_8_10]
  all_goals decide +kernel

def SixDet32S4_0_5_6_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S4_0_5_6_7_8_9_10 : detFuel 7 SixDet32M [0, 5, 6, 7, 8, 9, 10] 4 = SixDet32S4_0_5_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [0, 6, 7, 8, 9, 10] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [0, 5, 6, 8, 9, 10] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet32M [0, 5, 6, 7, 8, 10] 5))) ([]))) = SixDet32S4_0_5_6_7_8_9_10Val
  rw [SixDet32S5_0_6_7_8_9_10, SixDet32S5_0_5_6_8_9_10, SixDet32S5_0_5_6_7_8_10]
  all_goals decide +kernel

def SixDet32S4_1_2_3_6_8_9_10Val : UPoly := [(3,[(1,(-1,0,0,0,-1,0))]),(4,[(10,(-1,0,0,0,-1,0))]),(5,[(33,(-1,0,0,0,-1,0))]),(6,[(1,(-1,0,0,0,-1,-1)),(41,(-1,0,0,0,-1,0)),(1,(-1,0,0,0,-1,1))]),(7,[(2,(-1,0,0,0,-1,-1)),(15,(-1,0,0,0,-1,0)),(2,(-1,0,0,0,-1,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S4_1_2_3_6_8_9_10 : detFuel 7 SixDet32M [1, 2, 3, 6, 8, 9, 10] 4 = SixDet32S4_1_2_3_6_8_9_10Val := by
  change addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [2, 3, 6, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [1, 3, 6, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [1, 2, 6, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet32M [1, 2, 3, 6, 8, 10] 5))) ([])))) = SixDet32S4_1_2_3_6_8_9_10Val
  rw [SixDet32S5_2_3_6_8_9_10, SixDet32S5_1_3_6_8_9_10, SixDet32S5_1_2_6_8_9_10, SixDet32S5_1_2_3_6_8_10]
  all_goals decide +kernel

def SixDet32S4_1_2_4_6_8_9_10Val : UPoly := [(3,[(1,(-1,0,0,0,0,0))]),(4,[(9,(-1,0,0,0,0,0))]),(5,[(26,(-1,0,0,0,0,0))]),(6,[(1,(-1,0,0,0,0,-1)),(27,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1))]),(7,[(2,(-1,0,0,0,0,-1)),(7,(-1,0,0,0,0,0)),(2,(-1,0,0,0,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S4_1_2_4_6_8_9_10 : detFuel 7 SixDet32M [1, 2, 4, 6, 8, 9, 10] 4 = SixDet32S4_1_2_4_6_8_9_10Val := by
  change addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [2, 4, 6, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [1, 4, 6, 8, 9, 10] 5))) (addUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet32M [1, 2, 6, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet32M [1, 2, 4, 6, 8, 10] 5))) ([])))) = SixDet32S4_1_2_4_6_8_9_10Val
  rw [SixDet32S5_2_4_6_8_9_10, SixDet32S5_1_4_6_8_9_10, SixDet32S5_1_2_6_8_9_10, SixDet32S5_1_2_4_6_8_10]
  all_goals decide +kernel

def SixDet32S4_1_2_5_6_8_9_10Val : UPoly := [(2,[(1,(-1,0,0,0,0,0))]),(3,[(12,(-1,0,0,0,0,0))]),(4,[(52,(-1,0,0,0,0,0))]),(5,[(1,(-1,0,0,0,0,-1)),(100,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1))]),(6,[(4,(-1,0,0,0,0,-1)),(83,(-1,0,0,0,0,0)),(4,(-1,0,0,0,0,1))]),(7,[(4,(-1,0,0,0,0,-1)),(22,(-1,0,0,0,0,0)),(4,(-1,0,0,0,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S4_1_2_5_6_8_9_10 : detFuel 7 SixDet32M [1, 2, 5, 6, 8, 9, 10] 4 = SixDet32S4_1_2_5_6_8_9_10Val := by
  change addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [2, 5, 6, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [1, 5, 6, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [1, 2, 6, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet32M [1, 2, 5, 6, 8, 10] 5))) ([])))) = SixDet32S4_1_2_5_6_8_9_10Val
  rw [SixDet32S5_2_5_6_8_9_10, SixDet32S5_1_5_6_8_9_10, SixDet32S5_1_2_6_8_9_10, SixDet32S5_1_2_5_6_8_10]
  all_goals decide +kernel

def SixDet32S4_1_2_6_7_8_9_10Val : UPoly := [(4,[(1,(-1,0,0,1,0,0))]),(5,[(6,(-1,0,0,1,0,0))]),(6,[(1,(-1,0,-1,1,0,0)),(10,(-1,0,0,1,0,0)),(1,(-1,0,0,1,0,1))]),(7,[(2,(-1,0,-1,1,0,0)),(-1,(-1,0,-1,1,0,1)),(4,(-1,0,0,1,0,0)),(2,(-1,0,0,1,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S4_1_2_6_7_8_9_10 : detFuel 7 SixDet32M [1, 2, 6, 7, 8, 9, 10] 4 = SixDet32S4_1_2_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [2, 6, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [1, 6, 7, 8, 9, 10] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [1, 2, 6, 8, 9, 10] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet32M [1, 2, 6, 7, 8, 10] 5))) ([])))) = SixDet32S4_1_2_6_7_8_9_10Val
  rw [SixDet32S5_2_6_7_8_9_10, SixDet32S5_1_6_7_8_9_10, SixDet32S5_1_2_6_8_9_10, SixDet32S5_1_2_6_7_8_10]
  all_goals decide +kernel

def SixDet32S4_1_3_4_6_8_9_10Val : UPoly := [(3,[(-1,(-1,0,0,0,-1,0))]),(4,[(1,(-1,0,0,-1,-1,0)),(-10,(-1,0,0,0,-1,0))]),(5,[(6,(-1,0,0,-1,-1,0)),(-33,(-1,0,0,0,-1,0))]),(6,[(1,(-1,0,0,-1,-1,-1)),(10,(-1,0,0,-1,-1,0)),(-1,(-1,0,0,0,-1,-1)),(-41,(-1,0,0,0,-1,0)),(-1,(-1,0,0,0,-1,1)),(1,(-1,0,1,-1,-1,0))]),(7,[(2,(-1,0,0,-1,-1,-1)),(4,(-1,0,0,-1,-1,0)),(-2,(-1,0,0,0,-1,-1)),(-15,(-1,0,0,0,-1,0)),(-2,(-1,0,0,0,-1,1)),(-1,(-1,0,1,-1,-1,-1)),(2,(-1,0,1,-1,-1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S4_1_3_4_6_8_9_10 : detFuel 7 SixDet32M [1, 3, 4, 6, 8, 9, 10] 4 = SixDet32S4_1_3_4_6_8_9_10Val := by
  change addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [3, 4, 6, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [1, 4, 6, 8, 9, 10] 5))) (addUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet32M [1, 3, 6, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet32M [1, 3, 4, 6, 8, 10] 5))) ([])))) = SixDet32S4_1_3_4_6_8_9_10Val
  rw [SixDet32S5_3_4_6_8_9_10, SixDet32S5_1_4_6_8_9_10, SixDet32S5_1_3_6_8_9_10, SixDet32S5_1_3_4_6_8_10]
  all_goals decide +kernel

def SixDet32S4_1_3_5_6_8_9_10Val : UPoly := [(4,[(1,(-1,0,0,-1,-1,0))]),(5,[(6,(-1,0,0,-1,-1,0))]),(6,[(1,(-1,0,0,-1,-1,-1)),(10,(-1,0,0,-1,-1,0)),(1,(-1,0,1,-1,-1,0))]),(7,[(2,(-1,0,0,-1,-1,-1)),(4,(-1,0,0,-1,-1,0)),(-1,(-1,0,1,-1,-1,-1)),(2,(-1,0,1,-1,-1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S4_1_3_5_6_8_9_10 : detFuel 7 SixDet32M [1, 3, 5, 6, 8, 9, 10] 4 = SixDet32S4_1_3_5_6_8_9_10Val := by
  change addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [3, 5, 6, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [1, 5, 6, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [1, 3, 6, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet32M [1, 3, 5, 6, 8, 10] 5))) ([])))) = SixDet32S4_1_3_5_6_8_9_10Val
  rw [SixDet32S5_3_5_6_8_9_10, SixDet32S5_1_5_6_8_9_10, SixDet32S5_1_3_6_8_9_10, SixDet32S5_1_3_5_6_8_10]
  all_goals decide +kernel

def SixDet32S4_1_3_6_7_8_9_10Val : UPoly := [(2,[(1,(-1,0,0,0,-1,0))]),(3,[(13,(-1,0,0,0,-1,0))]),(4,[(60,(-1,0,0,0,-1,0))]),(5,[(1,(-1,0,-1,0,-1,0)),(1,(-1,0,0,0,-1,-1)),(120,(-1,0,0,0,-1,0)),(1,(-1,0,0,0,-1,1)),(1,(-1,0,1,0,-1,0))]),(6,[(4,(-1,0,-1,0,-1,0)),(4,(-1,0,0,0,-1,-1)),(99,(-1,0,0,0,-1,0)),(4,(-1,0,0,0,-1,1)),(4,(-1,0,1,0,-1,0))]),(7,[(3,(-1,0,-1,0,-1,0)),(1,(-1,0,-1,0,-1,1)),(3,(-1,0,0,0,-1,-1)),(25,(-1,0,0,0,-1,0)),(3,(-1,0,0,0,-1,1)),(1,(-1,0,1,0,-1,-1)),(3,(-1,0,1,0,-1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S4_1_3_6_7_8_9_10 : detFuel 7 SixDet32M [1, 3, 6, 7, 8, 9, 10] 4 = SixDet32S4_1_3_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [3, 6, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [1, 6, 7, 8, 9, 10] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [1, 3, 6, 8, 9, 10] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet32M [1, 3, 6, 7, 8, 10] 5))) ([])))) = SixDet32S4_1_3_6_7_8_9_10Val
  rw [SixDet32S5_3_6_7_8_9_10, SixDet32S5_1_6_7_8_9_10, SixDet32S5_1_3_6_8_9_10, SixDet32S5_1_3_6_7_8_10]
  all_goals decide +kernel

def SixDet32S4_1_4_5_6_8_9_10Val : UPoly := [(2,[(1,(-1,0,0,0,0,0))]),(3,[(-1,(-1,0,0,-1,0,0)),(12,(-1,0,0,0,0,0))]),(4,[(-7,(-1,0,0,-1,0,0)),(52,(-1,0,0,0,0,0))]),(5,[(-1,(-1,0,0,-1,0,-1)),(-16,(-1,0,0,-1,0,0)),(1,(-1,0,0,0,0,-1)),(100,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1)),(-1,(-1,0,1,-1,0,0))]),(6,[(-3,(-1,0,0,-1,0,-1)),(-14,(-1,0,0,-1,0,0)),(4,(-1,0,0,0,0,-1)),(83,(-1,0,0,0,0,0)),(4,(-1,0,0,0,0,1)),(1,(-1,0,1,-1,0,-1)),(-3,(-1,0,1,-1,0,0))]),(7,[(-2,(-1,0,0,-1,0,-1)),(-4,(-1,0,0,-1,0,0)),(4,(-1,0,0,0,0,-1)),(22,(-1,0,0,0,0,0)),(4,(-1,0,0,0,0,1)),(1,(-1,0,1,-1,0,-1)),(-2,(-1,0,1,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S4_1_4_5_6_8_9_10 : detFuel 7 SixDet32M [1, 4, 5, 6, 8, 9, 10] 4 = SixDet32S4_1_4_5_6_8_9_10Val := by
  change addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [4, 5, 6, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet32M [1, 5, 6, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [1, 4, 6, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet32M [1, 4, 5, 6, 8, 10] 5))) ([])))) = SixDet32S4_1_4_5_6_8_9_10Val
  rw [SixDet32S5_4_5_6_8_9_10, SixDet32S5_1_5_6_8_9_10, SixDet32S5_1_4_6_8_9_10, SixDet32S5_1_4_5_6_8_10]
  all_goals decide +kernel

def SixDet32S4_1_4_6_7_8_9_10Val : UPoly := [(2,[(1,(-1,0,0,0,0,0))]),(3,[(12,(-1,0,0,0,0,0))]),(4,[(50,(-1,0,0,0,0,0)),(1,(-1,0,0,1,0,0))]),(5,[(1,(-1,0,-1,0,0,0)),(1,(-1,0,0,0,0,-1)),(87,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1)),(6,(-1,0,0,1,0,0)),(1,(-1,0,1,0,0,0))]),(6,[(3,(-1,0,-1,0,0,0)),(1,(-1,0,-1,1,0,0)),(4,(-1,0,0,0,0,-1)),(58,(-1,0,0,0,0,0)),(4,(-1,0,0,0,0,1)),(10,(-1,0,0,1,0,0)),(1,(-1,0,0,1,0,1)),(3,(-1,0,1,0,0,0))]),(7,[(1,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,0,1)),(2,(-1,0,-1,1,0,0)),(-1,(-1,0,-1,1,0,1)),(3,(-1,0,0,0,0,-1)),(10,(-1,0,0,0,0,0)),(3,(-1,0,0,0,0,1)),(4,(-1,0,0,1,0,0)),(2,(-1,0,0,1,0,1)),(1,(-1,0,1,0,0,-1)),(1,(-1,0,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S4_1_4_6_7_8_9_10 : detFuel 7 SixDet32M [1, 4, 6, 7, 8, 9, 10] 4 = SixDet32S4_1_4_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [4, 6, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet32M [1, 6, 7, 8, 9, 10] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [1, 4, 6, 8, 9, 10] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet32M [1, 4, 6, 7, 8, 10] 5))) ([])))) = SixDet32S4_1_4_6_7_8_9_10Val
  rw [SixDet32S5_4_6_7_8_9_10, SixDet32S5_1_6_7_8_9_10, SixDet32S5_1_4_6_8_9_10, SixDet32S5_1_4_6_7_8_10]
  all_goals decide +kernel

def SixDet32S4_1_5_6_7_8_9_10Val : UPoly := [(1,[(1,(-1,0,0,0,0,0))]),(2,[(15,(-1,0,0,0,0,0))]),(3,[(85,(-1,0,0,0,0,0))]),(4,[(1,(-1,0,-1,0,0,0)),(1,(-1,0,0,0,0,-1)),(230,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1)),(1,(-1,0,1,0,0,0))]),(5,[(6,(-1,0,-1,0,0,0)),(6,(-1,0,0,0,0,-1)),(306,(-1,0,0,0,0,0)),(6,(-1,0,0,0,0,1)),(6,(-1,0,1,0,0,0))]),(6,[(10,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,0,1)),(11,(-1,0,0,0,0,-1)),(182,(-1,0,0,0,0,0)),(11,(-1,0,0,0,0,1)),(1,(-1,0,1,0,0,-1)),(10,(-1,0,1,0,0,0))]),(7,[(4,(-1,0,-1,0,0,0)),(2,(-1,0,-1,0,0,1)),(6,(-1,0,0,0,0,-1)),(35,(-1,0,0,0,0,0)),(6,(-1,0,0,0,0,1)),(2,(-1,0,1,0,0,-1)),(4,(-1,0,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S4_1_5_6_7_8_9_10 : detFuel 7 SixDet32M [1, 5, 6, 7, 8, 9, 10] 4 = SixDet32S4_1_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [5, 6, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [1, 6, 7, 8, 9, 10] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [1, 5, 6, 8, 9, 10] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet32M [1, 5, 6, 7, 8, 10] 5))) ([])))) = SixDet32S4_1_5_6_7_8_9_10Val
  rw [SixDet32S5_5_6_7_8_9_10, SixDet32S5_1_6_7_8_9_10, SixDet32S5_1_5_6_8_9_10, SixDet32S5_1_5_6_7_8_10]
  all_goals decide +kernel

def SixDet32S4_2_3_4_6_8_9_10Val : UPoly := [(2,[(1,(0,0,0,0,-1,0))]),(3,[(-1,(-1,0,0,0,0,0)),(12,(0,0,0,0,-1,0))]),(4,[(-9,(-1,0,0,0,0,0)),(1,(0,0,0,-1,-1,0)),(52,(0,0,0,0,-1,0))]),(5,[(-26,(-1,0,0,0,0,0)),(6,(0,0,0,-1,-1,0)),(1,(0,0,0,0,-1,-1)),(100,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1))]),(6,[(-1,(-1,0,0,0,0,-1)),(-27,(-1,0,0,0,0,0)),(-1,(-1,0,0,0,0,1)),(1,(0,0,0,-1,-1,-1)),(10,(0,0,0,-1,-1,0)),(4,(0,0,0,0,-1,-1)),(83,(0,0,0,0,-1,0)),(4,(0,0,0,0,-1,1)),(1,(0,0,1,-1,-1,0))]),(7,[(-2,(-1,0,0,0,0,-1)),(-7,(-1,0,0,0,0,0)),(-2,(-1,0,0,0,0,1)),(2,(0,0,0,-1,-1,-1)),(4,(0,0,0,-1,-1,0)),(4,(0,0,0,0,-1,-1)),(22,(0,0,0,0,-1,0)),(4,(0,0,0,0,-1,1)),(-1,(0,0,1,-1,-1,-1)),(2,(0,0,1,-1,-1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S4_2_3_4_6_8_9_10 : detFuel 7 SixDet32M [2, 3, 4, 6, 8, 9, 10] 4 = SixDet32S4_2_3_4_6_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [3, 4, 6, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [2, 4, 6, 8, 9, 10] 5))) (addUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet32M [2, 3, 6, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet32M [2, 3, 4, 6, 8, 10] 5))) ([])))) = SixDet32S4_2_3_4_6_8_9_10Val
  rw [SixDet32S5_3_4_6_8_9_10, SixDet32S5_2_4_6_8_9_10, SixDet32S5_2_3_6_8_9_10, SixDet32S5_2_3_4_6_8_10]
  all_goals decide +kernel

def SixDet32S4_2_3_5_6_8_9_10Val : UPoly := [(2,[(-1,(-1,0,0,0,0,0))]),(3,[(-12,(-1,0,0,0,0,0)),(1,(0,0,0,0,-1,0))]),(4,[(-52,(-1,0,0,0,0,0)),(1,(0,0,0,-1,-1,0)),(9,(0,0,0,0,-1,0))]),(5,[(-1,(-1,0,0,0,0,-1)),(-100,(-1,0,0,0,0,0)),(-1,(-1,0,0,0,0,1)),(6,(0,0,0,-1,-1,0)),(26,(0,0,0,0,-1,0))]),(6,[(-4,(-1,0,0,0,0,-1)),(-83,(-1,0,0,0,0,0)),(-4,(-1,0,0,0,0,1)),(1,(0,0,0,-1,-1,-1)),(10,(0,0,0,-1,-1,0)),(1,(0,0,0,0,-1,-1)),(27,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1)),(1,(0,0,1,-1,-1,0))]),(7,[(-4,(-1,0,0,0,0,-1)),(-22,(-1,0,0,0,0,0)),(-4,(-1,0,0,0,0,1)),(2,(0,0,0,-1,-1,-1)),(4,(0,0,0,-1,-1,0)),(2,(0,0,0,0,-1,-1)),(7,(0,0,0,0,-1,0)),(2,(0,0,0,0,-1,1)),(-1,(0,0,1,-1,-1,-1)),(2,(0,0,1,-1,-1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S4_2_3_5_6_8_9_10 : detFuel 7 SixDet32M [2, 3, 5, 6, 8, 9, 10] 4 = SixDet32S4_2_3_5_6_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [3, 5, 6, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [2, 5, 6, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [2, 3, 6, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet32M [2, 3, 5, 6, 8, 10] 5))) ([])))) = SixDet32S4_2_3_5_6_8_9_10Val
  rw [SixDet32S5_3_5_6_8_9_10, SixDet32S5_2_5_6_8_9_10, SixDet32S5_2_3_6_8_9_10, SixDet32S5_2_3_5_6_8_10]
  all_goals decide +kernel

def typedRowShape32_309 : LPoly := [(1,(0,0,0,0,-1,0))]
def typedRowShape32_310 : LPoly := [(12,(0,0,0,0,-1,0))]
def typedRowShape32_311 : LPoly := [(-1,(-1,0,0,1,0,0)),(50,(0,0,0,0,-1,0)),(1,(0,0,0,1,-1,0))]
def typedRowShape32_312 : LPoly := [(-6,(-1,0,0,1,0,0)),(1,(0,0,-1,0,-1,0)),(1,(0,0,0,0,-1,-1)),(87,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1)),(6,(0,0,0,1,-1,0)),(1,(0,0,1,0,-1,0))]
def typedRowShape32_313 : LPoly := [(-1,(-1,0,-1,1,0,0)),(-10,(-1,0,0,1,0,0)),(-1,(-1,0,0,1,0,1)),(4,(0,0,-1,0,-1,0)),(1,(0,0,-1,1,-1,0)),(3,(0,0,0,0,-1,-1)),(58,(0,0,0,0,-1,0)),(3,(0,0,0,0,-1,1)),(10,(0,0,0,1,-1,0)),(1,(0,0,0,1,-1,1)),(4,(0,0,1,0,-1,0))]
def typedRowShape32_314 : LPoly := [(-2,(-1,0,-1,1,0,0)),(1,(-1,0,-1,1,0,1)),(-4,(-1,0,0,1,0,0)),(-2,(-1,0,0,1,0,1)),(3,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,-1,1)),(2,(0,0,-1,1,-1,0)),(-1,(0,0,-1,1,-1,1)),(1,(0,0,0,0,-1,-1)),(10,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1)),(4,(0,0,0,1,-1,0)),(2,(0,0,0,1,-1,1)),(1,(0,0,1,0,-1,-1)),(3,(0,0,1,0,-1,0))]
def SixDet32S4_2_3_6_7_8_9_10Val : UPoly := [(2,typedRowShape32_309),(3,typedRowShape32_310),(4,typedRowShape32_311),(5,typedRowShape32_312),(6,typedRowShape32_313),(7,typedRowShape32_314)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S4_2_3_6_7_8_9_10 : detFuel 7 SixDet32M [2, 3, 6, 7, 8, 9, 10] 4 = SixDet32S4_2_3_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [3, 6, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [2, 6, 7, 8, 9, 10] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [2, 3, 6, 8, 9, 10] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet32M [2, 3, 6, 7, 8, 10] 5))) ([])))) = SixDet32S4_2_3_6_7_8_9_10Val
  rw [SixDet32S5_3_6_7_8_9_10, SixDet32S5_2_6_7_8_9_10, SixDet32S5_2_3_6_8_9_10, SixDet32S5_2_3_6_7_8_10]
  all_goals decide +kernel

def SixDet32S4_2_4_5_6_8_9_10Val : UPoly := [(1,[(-1,(0,0,0,0,0,0))]),(2,[(-14,(0,0,0,0,0,0))]),(3,[(-1,(0,0,0,-1,0,0)),(-74,(0,0,0,0,0,0))]),(4,[(-7,(0,0,0,-1,0,0)),(-1,(0,0,0,0,0,-1)),(-187,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1))]),(5,[(-1,(0,0,0,-1,0,-1)),(-16,(0,0,0,-1,0,0)),(-6,(0,0,0,0,0,-1)),(-236,(0,0,0,0,0,0)),(-6,(0,0,0,0,0,1)),(-1,(0,0,1,-1,0,0))]),(6,[(-3,(0,0,0,-1,0,-1)),(-14,(0,0,0,-1,0,0)),(-11,(0,0,0,0,0,-1)),(-139,(0,0,0,0,0,0)),(-11,(0,0,0,0,0,1)),(1,(0,0,1,-1,0,-1)),(-3,(0,0,1,-1,0,0))]),(7,[(-2,(0,0,0,-1,0,-1)),(-4,(0,0,0,-1,0,0)),(-6,(0,0,0,0,0,-1)),(-29,(0,0,0,0,0,0)),(-6,(0,0,0,0,0,1)),(1,(0,0,1,-1,0,-1)),(-2,(0,0,1,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S4_2_4_5_6_8_9_10 : detFuel 7 SixDet32M [2, 4, 5, 6, 8, 9, 10] 4 = SixDet32S4_2_4_5_6_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [4, 5, 6, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet32M [2, 5, 6, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [2, 4, 6, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet32M [2, 4, 5, 6, 8, 10] 5))) ([])))) = SixDet32S4_2_4_5_6_8_9_10Val
  rw [SixDet32S5_4_5_6_8_9_10, SixDet32S5_2_5_6_8_9_10, SixDet32S5_2_4_6_8_9_10, SixDet32S5_2_4_5_6_8_10]
  all_goals decide +kernel

def typedRowShape32_315 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRowShape32_316 : LPoly := [(11,(0,0,0,0,0,0)),(-1,(0,0,0,1,0,0))]
def typedRowShape32_317 : LPoly := [(41,(0,0,0,0,0,0)),(-7,(0,0,0,1,0,0))]
def typedRowShape32_318 : LPoly := [(1,(0,0,-1,0,0,0)),(-1,(0,0,-1,1,0,0)),(1,(0,0,0,0,0,-1)),(61,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(-16,(0,0,0,1,0,0)),(-1,(0,0,0,1,0,1)),(1,(0,0,1,0,0,0))]
def typedRowShape32_319 : LPoly := [(3,(0,0,-1,0,0,0)),(-3,(0,0,-1,1,0,0)),(1,(0,0,-1,1,0,1)),(3,(0,0,0,0,0,-1)),(31,(0,0,0,0,0,0)),(3,(0,0,0,0,0,1)),(-14,(0,0,0,1,0,0)),(-3,(0,0,0,1,0,1)),(3,(0,0,1,0,0,0))]
def typedRowShape32_320 : LPoly := [(1,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(-2,(0,0,-1,1,0,0)),(1,(0,0,-1,1,0,1)),(1,(0,0,0,0,0,-1)),(3,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(-4,(0,0,0,1,0,0)),(-2,(0,0,0,1,0,1)),(1,(0,0,1,0,0,-1)),(1,(0,0,1,0,0,0))]
def SixDet32S4_2_4_6_7_8_9_10Val : UPoly := [(2,typedRowShape32_315),(3,typedRowShape32_316),(4,typedRowShape32_317),(5,typedRowShape32_318),(6,typedRowShape32_319),(7,typedRowShape32_320)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S4_2_4_6_7_8_9_10 : detFuel 7 SixDet32M [2, 4, 6, 7, 8, 9, 10] 4 = SixDet32S4_2_4_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [4, 6, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet32M [2, 6, 7, 8, 9, 10] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [2, 4, 6, 8, 9, 10] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet32M [2, 4, 6, 7, 8, 10] 5))) ([])))) = SixDet32S4_2_4_6_7_8_9_10Val
  rw [SixDet32S5_4_6_7_8_9_10, SixDet32S5_2_6_7_8_9_10, SixDet32S5_2_4_6_8_9_10, SixDet32S5_2_4_6_7_8_10]
  all_goals decide +kernel

def typedRowShape32_321 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRowShape32_322 : LPoly := [(14,(0,0,0,0,0,0))]
def typedRowShape32_323 : LPoly := [(73,(0,0,0,0,0,0)),(1,(0,0,0,1,0,0))]
def typedRowShape32_324 : LPoly := [(1,(0,0,-1,0,0,0)),(1,(0,0,0,0,0,-1)),(178,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(7,(0,0,0,1,0,0)),(1,(0,0,1,0,0,0))]
def typedRowShape32_325 : LPoly := [(6,(0,0,-1,0,0,0)),(1,(0,0,-1,1,0,0)),(5,(0,0,0,0,0,-1)),(206,(0,0,0,0,0,0)),(5,(0,0,0,0,0,1)),(16,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(6,(0,0,1,0,0,0))]
def typedRowShape32_326 : LPoly := [(10,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(3,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,0,1)),(7,(0,0,0,0,0,-1)),(99,(0,0,0,0,0,0)),(7,(0,0,0,0,0,1)),(14,(0,0,0,1,0,0)),(3,(0,0,0,1,0,1)),(1,(0,0,1,0,0,-1)),(10,(0,0,1,0,0,0))]
def typedRowShape32_327 : LPoly := [(4,(0,0,-1,0,0,0)),(2,(0,0,-1,0,0,1)),(2,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,0,1)),(2,(0,0,0,0,0,-1)),(13,(0,0,0,0,0,0)),(2,(0,0,0,0,0,1)),(4,(0,0,0,1,0,0)),(2,(0,0,0,1,0,1)),(2,(0,0,1,0,0,-1)),(4,(0,0,1,0,0,0))]
def SixDet32S4_2_5_6_7_8_9_10Val : UPoly := [(1,typedRowShape32_321),(2,typedRowShape32_322),(3,typedRowShape32_323),(4,typedRowShape32_324),(5,typedRowShape32_325),(6,typedRowShape32_326),(7,typedRowShape32_327)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S4_2_5_6_7_8_9_10 : detFuel 7 SixDet32M [2, 5, 6, 7, 8, 9, 10] 4 = SixDet32S4_2_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [5, 6, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [2, 6, 7, 8, 9, 10] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [2, 5, 6, 8, 9, 10] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet32M [2, 5, 6, 7, 8, 10] 5))) ([])))) = SixDet32S4_2_5_6_7_8_9_10Val
  rw [SixDet32S5_5_6_7_8_9_10, SixDet32S5_2_6_7_8_9_10, SixDet32S5_2_5_6_8_9_10, SixDet32S5_2_5_6_7_8_10]
  all_goals decide +kernel

def typedRowShape32_328 : LPoly := [(1,(-1,0,0,0,0,0))]
def typedRowShape32_329 : LPoly := [(-1,(-1,0,0,-1,0,0)),(12,(-1,0,0,0,0,0)),(-1,(0,0,0,-1,-1,0)),(-1,(0,0,0,0,-1,0))]
def typedRowShape32_330 : LPoly := [(-7,(-1,0,0,-1,0,0)),(52,(-1,0,0,0,0,0)),(-8,(0,0,0,-1,-1,0)),(-9,(0,0,0,0,-1,0))]
def typedRowShape32_331 : LPoly := [(-1,(-1,0,0,-1,0,-1)),(-16,(-1,0,0,-1,0,0)),(1,(-1,0,0,0,0,-1)),(100,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1)),(-1,(-1,0,1,-1,0,0)),(-1,(0,0,0,-1,-1,-1)),(-22,(0,0,0,-1,-1,0)),(-26,(0,0,0,0,-1,0)),(-1,(0,0,1,-1,-1,0))]
def typedRowShape32_332 : LPoly := [(-3,(-1,0,0,-1,0,-1)),(-14,(-1,0,0,-1,0,0)),(4,(-1,0,0,0,0,-1)),(83,(-1,0,0,0,0,0)),(4,(-1,0,0,0,0,1)),(1,(-1,0,1,-1,0,-1)),(-3,(-1,0,1,-1,0,0)),(-4,(0,0,0,-1,-1,-1)),(-24,(0,0,0,-1,-1,0)),(-1,(0,0,0,0,-1,-1)),(-27,(0,0,0,0,-1,0)),(-1,(0,0,0,0,-1,1)),(1,(0,0,1,-1,-1,-1)),(-4,(0,0,1,-1,-1,0))]
def typedRowShape32_333 : LPoly := [(-2,(-1,0,0,-1,0,-1)),(-4,(-1,0,0,-1,0,0)),(4,(-1,0,0,0,0,-1)),(22,(-1,0,0,0,0,0)),(4,(-1,0,0,0,0,1)),(1,(-1,0,1,-1,0,-1)),(-2,(-1,0,1,-1,0,0)),(-4,(0,0,0,-1,-1,-1)),(-8,(0,0,0,-1,-1,0)),(-2,(0,0,0,0,-1,-1)),(-7,(0,0,0,0,-1,0)),(-2,(0,0,0,0,-1,1)),(2,(0,0,1,-1,-1,-1)),(-4,(0,0,1,-1,-1,0))]
def SixDet32S4_3_4_5_6_8_9_10Val : UPoly := [(2,typedRowShape32_328),(3,typedRowShape32_329),(4,typedRowShape32_330),(5,typedRowShape32_331),(6,typedRowShape32_332),(7,typedRowShape32_333)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S4_3_4_5_6_8_9_10 : detFuel 7 SixDet32M [3, 4, 5, 6, 8, 9, 10] 4 = SixDet32S4_3_4_5_6_8_9_10Val := by
  change addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [4, 5, 6, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet32M [3, 5, 6, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [3, 4, 6, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet32M [3, 4, 5, 6, 8, 10] 5))) ([])))) = SixDet32S4_3_4_5_6_8_9_10Val
  rw [SixDet32S5_4_5_6_8_9_10, SixDet32S5_3_5_6_8_9_10, SixDet32S5_3_4_6_8_9_10, SixDet32S5_3_4_5_6_8_10]
  all_goals decide +kernel

def typedRowShape32_334 : LPoly := [(-1,(0,0,0,0,-1,0))]
def typedRowShape32_335 : LPoly := [(1,(-1,0,0,0,0,0)),(-16,(0,0,0,0,-1,0))]
def typedRowShape32_336 : LPoly := [(12,(-1,0,0,0,0,0)),(-97,(0,0,0,0,-1,0))]
def typedRowShape32_337 : LPoly := [(50,(-1,0,0,0,0,0)),(1,(-1,0,0,1,0,0)),(-1,(0,0,-1,0,-1,0)),(-1,(0,0,0,-1,-1,0)),(-1,(0,0,0,0,-1,-1)),(-280,(0,0,0,0,-1,0)),(-1,(0,0,0,0,-1,1)),(-1,(0,0,0,1,-1,0)),(-1,(0,0,1,0,-1,0))]
def typedRowShape32_338 : LPoly := [(1,(-1,0,-1,0,0,0)),(1,(-1,0,0,0,0,-1)),(87,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1)),(6,(-1,0,0,1,0,0)),(1,(-1,0,1,0,0,0)),(-7,(0,0,-1,0,-1,0)),(-6,(0,0,0,-1,-1,0)),(-7,(0,0,0,0,-1,-1)),(-393,(0,0,0,0,-1,0)),(-7,(0,0,0,0,-1,1)),(-6,(0,0,0,1,-1,0)),(-7,(0,0,1,0,-1,0))]
def typedRowShape32_339 : LPoly := [(3,(-1,0,-1,0,0,0)),(1,(-1,0,-1,1,0,0)),(4,(-1,0,0,0,0,-1)),(58,(-1,0,0,0,0,0)),(4,(-1,0,0,0,0,1)),(10,(-1,0,0,1,0,0)),(1,(-1,0,0,1,0,1)),(3,(-1,0,1,0,0,0)),(-14,(0,0,-1,0,-1,0)),(-1,(0,0,-1,0,-1,1)),(-1,(0,0,-1,1,-1,0)),(-1,(0,0,0,-1,-1,-1)),(-10,(0,0,0,-1,-1,0)),(-14,(0,0,0,0,-1,-1)),(-240,(0,0,0,0,-1,0)),(-14,(0,0,0,0,-1,1)),(-10,(0,0,0,1,-1,0)),(-1,(0,0,0,1,-1,1)),(-1,(0,0,1,-1,-1,0)),(-1,(0,0,1,0,-1,-1))]
def typedRowShape32_340 : LPoly := [(-14,(0,0,1,0,-1,0))]
def typedRowShape32_341 : LPoly := (typedRowShape32_339++typedRowShape32_340)
def typedRowShape32_342 : LPoly := [(1,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,0,1)),(2,(-1,0,-1,1,0,0)),(-1,(-1,0,-1,1,0,1)),(3,(-1,0,0,0,0,-1)),(10,(-1,0,0,0,0,0)),(3,(-1,0,0,0,0,1)),(4,(-1,0,0,1,0,0)),(2,(-1,0,0,1,0,1)),(1,(-1,0,1,0,0,-1)),(1,(-1,0,1,0,0,0)),(-7,(0,0,-1,0,-1,0)),(-3,(0,0,-1,0,-1,1)),(-2,(0,0,-1,1,-1,0)),(1,(0,0,-1,1,-1,1)),(-2,(0,0,0,-1,-1,-1)),(-4,(0,0,0,-1,-1,0)),(-7,(0,0,0,0,-1,-1)),(-45,(0,0,0,0,-1,0)),(-7,(0,0,0,0,-1,1))]
def typedRowShape32_343 : LPoly := [(-4,(0,0,0,1,-1,0)),(-2,(0,0,0,1,-1,1)),(1,(0,0,1,-1,-1,-1)),(-2,(0,0,1,-1,-1,0)),(-3,(0,0,1,0,-1,-1)),(-7,(0,0,1,0,-1,0))]
def typedRowShape32_344 : LPoly := (typedRowShape32_342++typedRowShape32_343)
def SixDet32S4_3_4_6_7_8_9_10Val : UPoly := [(1,typedRowShape32_334),(2,typedRowShape32_335),(3,typedRowShape32_336),(4,typedRowShape32_337),(5,typedRowShape32_338),(6,typedRowShape32_341),(7,typedRowShape32_344)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S4_3_4_6_7_8_9_10 : detFuel 7 SixDet32M [3, 4, 6, 7, 8, 9, 10] 4 = SixDet32S4_3_4_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [4, 6, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet32M [3, 6, 7, 8, 9, 10] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [3, 4, 6, 8, 9, 10] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet32M [3, 4, 6, 7, 8, 10] 5))) ([])))) = SixDet32S4_3_4_6_7_8_9_10Val
  rw [SixDet32S5_4_6_7_8_9_10, SixDet32S5_3_6_7_8_9_10, SixDet32S5_3_4_6_8_9_10, SixDet32S5_3_4_6_7_8_10]
  all_goals decide +kernel

def typedRowShape32_345 : LPoly := [(1,(-1,0,0,0,0,0))]
def typedRowShape32_346 : LPoly := [(15,(-1,0,0,0,0,0)),(-1,(0,0,0,0,-1,0))]
def typedRowShape32_347 : LPoly := [(85,(-1,0,0,0,0,0)),(-12,(0,0,0,0,-1,0))]
def typedRowShape32_348 : LPoly := [(1,(-1,0,-1,0,0,0)),(1,(-1,0,0,0,0,-1)),(230,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1)),(1,(-1,0,1,0,0,0)),(-1,(0,0,0,-1,-1,0)),(-50,(0,0,0,0,-1,0))]
def typedRowShape32_349 : LPoly := [(6,(-1,0,-1,0,0,0)),(6,(-1,0,0,0,0,-1)),(306,(-1,0,0,0,0,0)),(6,(-1,0,0,0,0,1)),(6,(-1,0,1,0,0,0)),(-1,(0,0,-1,0,-1,0)),(-6,(0,0,0,-1,-1,0)),(-1,(0,0,0,0,-1,-1)),(-87,(0,0,0,0,-1,0)),(-1,(0,0,0,0,-1,1)),(-1,(0,0,1,0,-1,0))]
def typedRowShape32_350 : LPoly := [(10,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,0,1)),(11,(-1,0,0,0,0,-1)),(182,(-1,0,0,0,0,0)),(11,(-1,0,0,0,0,1)),(1,(-1,0,1,0,0,-1)),(10,(-1,0,1,0,0,0)),(-3,(0,0,-1,0,-1,0)),(-1,(0,0,0,-1,-1,-1)),(-10,(0,0,0,-1,-1,0)),(-4,(0,0,0,0,-1,-1)),(-58,(0,0,0,0,-1,0)),(-4,(0,0,0,0,-1,1)),(-1,(0,0,1,-1,-1,0)),(-3,(0,0,1,0,-1,0))]
def typedRowShape32_351 : LPoly := [(4,(-1,0,-1,0,0,0)),(2,(-1,0,-1,0,0,1)),(6,(-1,0,0,0,0,-1)),(35,(-1,0,0,0,0,0)),(6,(-1,0,0,0,0,1)),(2,(-1,0,1,0,0,-1)),(4,(-1,0,1,0,0,0)),(-1,(0,0,-1,0,-1,0)),(-1,(0,0,-1,0,-1,1)),(-2,(0,0,0,-1,-1,-1)),(-4,(0,0,0,-1,-1,0)),(-3,(0,0,0,0,-1,-1)),(-10,(0,0,0,0,-1,0)),(-3,(0,0,0,0,-1,1)),(1,(0,0,1,-1,-1,-1)),(-2,(0,0,1,-1,-1,0)),(-1,(0,0,1,0,-1,-1)),(-1,(0,0,1,0,-1,0))]
def SixDet32S4_3_5_6_7_8_9_10Val : UPoly := [(1,typedRowShape32_345),(2,typedRowShape32_346),(3,typedRowShape32_347),(4,typedRowShape32_348),(5,typedRowShape32_349),(6,typedRowShape32_350),(7,typedRowShape32_351)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S4_3_5_6_7_8_9_10 : detFuel 7 SixDet32M [3, 5, 6, 7, 8, 9, 10] 4 = SixDet32S4_3_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [5, 6, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [3, 6, 7, 8, 9, 10] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [3, 5, 6, 8, 9, 10] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet32M [3, 5, 6, 7, 8, 10] 5))) ([])))) = SixDet32S4_3_5_6_7_8_9_10Val
  rw [SixDet32S5_5_6_7_8_9_10, SixDet32S5_3_6_7_8_9_10, SixDet32S5_3_5_6_8_9_10, SixDet32S5_3_5_6_7_8_10]
  all_goals decide +kernel

def typedRowShape32_352 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRowShape32_353 : LPoly := [(18,(0,0,0,0,0,0))]
def typedRowShape32_354 : LPoly := [(127,(0,0,0,0,0,0))]
def typedRowShape32_355 : LPoly := [(1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,-1)),(450,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(1,(0,0,0,1,0,0)),(1,(0,0,1,0,0,0))]
def typedRowShape32_356 : LPoly := [(9,(0,0,-1,0,0,0)),(7,(0,0,0,-1,0,0)),(9,(0,0,0,0,0,-1)),(851,(0,0,0,0,0,0)),(9,(0,0,0,0,0,1)),(7,(0,0,0,1,0,0)),(9,(0,0,1,0,0,0))]
def typedRowShape32_357 : LPoly := [(26,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(1,(0,0,-1,1,0,0)),(1,(0,0,0,-1,0,-1)),(16,(0,0,0,-1,0,0)),(27,(0,0,0,0,0,-1)),(839,(0,0,0,0,0,0)),(27,(0,0,0,0,0,1)),(16,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(1,(0,0,1,-1,0,0)),(1,(0,0,1,0,0,-1)),(26,(0,0,1,0,0,0))]
def typedRowShape32_358 : LPoly := [(28,(0,0,-1,0,0,0)),(5,(0,0,-1,0,0,1)),(3,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,0,1)),(3,(0,0,0,-1,0,-1)),(14,(0,0,0,-1,0,0)),(31,(0,0,0,0,0,-1)),(384,(0,0,0,0,0,0)),(31,(0,0,0,0,0,1)),(14,(0,0,0,1,0,0)),(3,(0,0,0,1,0,1)),(-1,(0,0,1,-1,0,-1)),(3,(0,0,1,-1,0,0)),(5,(0,0,1,0,0,-1)),(28,(0,0,1,0,0,0))]
def typedRowShape32_359 : LPoly := [(9,(0,0,-1,0,0,0)),(5,(0,0,-1,0,0,1)),(2,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,0,1)),(2,(0,0,0,-1,0,-1)),(4,(0,0,0,-1,0,0)),(11,(0,0,0,0,0,-1)),(58,(0,0,0,0,0,0)),(11,(0,0,0,0,0,1)),(4,(0,0,0,1,0,0)),(2,(0,0,0,1,0,1)),(-1,(0,0,1,-1,0,-1)),(2,(0,0,1,-1,0,0)),(5,(0,0,1,0,0,-1)),(9,(0,0,1,0,0,0))]
def SixDet32S4_4_5_6_7_8_9_10Val : UPoly := [(0,typedRowShape32_352),(1,typedRowShape32_353),(2,typedRowShape32_354),(3,typedRowShape32_355),(4,typedRowShape32_356),(5,typedRowShape32_357),(6,typedRowShape32_358),(7,typedRowShape32_359)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S4_4_5_6_7_8_9_10 : detFuel 7 SixDet32M [4, 5, 6, 7, 8, 9, 10] 4 = SixDet32S4_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet32M [5, 6, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [4, 6, 7, 8, 9, 10] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet32M [4, 5, 6, 8, 9, 10] 5))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 1, 0, 0)) (detFuel 6 SixDet32M [4, 5, 6, 7, 8, 10] 5))) ([])))) = SixDet32S4_4_5_6_7_8_9_10Val
  rw [SixDet32S5_5_6_7_8_9_10, SixDet32S5_4_6_7_8_9_10, SixDet32S5_4_5_6_8_9_10, SixDet32S5_4_5_6_7_8_10]
  all_goals decide +kernel

def SixDet32S3_0_1_2_5_6_8_9_10Val : UPoly := [(3,[(1,(-1,-1,0,0,0,0))]),(4,[(12,(-1,-1,0,0,0,0))]),(5,[(52,(-1,-1,0,0,0,0))]),(6,[(1,(-1,-1,0,0,0,-1)),(100,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,0,1))]),(7,[(4,(-1,-1,0,0,0,-1)),(83,(-1,-1,0,0,0,0)),(4,(-1,-1,0,0,0,1))]),(8,[(4,(-1,-1,0,0,0,-1)),(22,(-1,-1,0,0,0,0)),(4,(-1,-1,0,0,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S3_0_1_2_5_6_8_9_10 : detFuel 8 SixDet32M [0, 1, 2, 5, 6, 8, 9, 10] 3 = SixDet32S3_0_1_2_5_6_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 7 SixDet32M [1, 2, 5, 6, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet32M [0, 2, 5, 6, 8, 9, 10] 4))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 1, 0)) (detFuel 7 SixDet32M [0, 1, 2, 6, 8, 9, 10] 4))) ([]))) = SixDet32S3_0_1_2_5_6_8_9_10Val
  rw [SixDet32S4_1_2_5_6_8_9_10, SixDet32S4_0_2_5_6_8_9_10, SixDet32S4_0_1_2_6_8_9_10]
  all_goals decide +kernel

def SixDet32S3_0_1_4_5_6_8_9_10Val : UPoly := [(3,[(1,(-1,-1,0,0,0,0))]),(4,[(-1,(-1,-1,0,-1,0,0)),(12,(-1,-1,0,0,0,0))]),(5,[(-7,(-1,-1,0,-1,0,0)),(52,(-1,-1,0,0,0,0))]),(6,[(-1,(-1,-1,0,-1,0,-1)),(-16,(-1,-1,0,-1,0,0)),(1,(-1,-1,0,0,0,-1)),(100,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,0,1)),(-1,(-1,-1,1,-1,0,0))]),(7,[(-3,(-1,-1,0,-1,0,-1)),(-14,(-1,-1,0,-1,0,0)),(4,(-1,-1,0,0,0,-1)),(83,(-1,-1,0,0,0,0)),(4,(-1,-1,0,0,0,1)),(1,(-1,-1,1,-1,0,-1)),(-3,(-1,-1,1,-1,0,0))]),(8,[(-2,(-1,-1,0,-1,0,-1)),(-4,(-1,-1,0,-1,0,0)),(4,(-1,-1,0,0,0,-1)),(22,(-1,-1,0,0,0,0)),(4,(-1,-1,0,0,0,1)),(1,(-1,-1,1,-1,0,-1)),(-2,(-1,-1,1,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S3_0_1_4_5_6_8_9_10 : detFuel 8 SixDet32M [0, 1, 4, 5, 6, 8, 9, 10] 3 = SixDet32S3_0_1_4_5_6_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 7 SixDet32M [1, 4, 5, 6, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet32M [0, 4, 5, 6, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet32M [0, 1, 5, 6, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 1, 0)) (detFuel 7 SixDet32M [0, 1, 4, 6, 8, 9, 10] 4))) ([])))) = SixDet32S3_0_1_4_5_6_8_9_10Val
  rw [SixDet32S4_1_4_5_6_8_9_10, SixDet32S4_0_4_5_6_8_9_10, SixDet32S4_0_1_5_6_8_9_10, SixDet32S4_0_1_4_6_8_9_10]
  all_goals decide +kernel

def SixDet32S3_0_1_5_6_7_8_9_10Val : UPoly := [(2,[(1,(-1,-1,0,0,0,0))]),(3,[(15,(-1,-1,0,0,0,0))]),(4,[(85,(-1,-1,0,0,0,0))]),(5,[(1,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,0,0,-1)),(230,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,0,1)),(1,(-1,-1,1,0,0,0))]),(6,[(6,(-1,-1,-1,0,0,0)),(6,(-1,-1,0,0,0,-1)),(306,(-1,-1,0,0,0,0)),(6,(-1,-1,0,0,0,1)),(6,(-1,-1,1,0,0,0))]),(7,[(10,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,0,0,1)),(11,(-1,-1,0,0,0,-1)),(182,(-1,-1,0,0,0,0)),(11,(-1,-1,0,0,0,1)),(1,(-1,-1,1,0,0,-1)),(10,(-1,-1,1,0,0,0))]),(8,[(4,(-1,-1,-1,0,0,0)),(2,(-1,-1,-1,0,0,1)),(6,(-1,-1,0,0,0,-1)),(35,(-1,-1,0,0,0,0)),(6,(-1,-1,0,0,0,1)),(2,(-1,-1,1,0,0,-1)),(4,(-1,-1,1,0,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S3_0_1_5_6_7_8_9_10 : detFuel 8 SixDet32M [0, 1, 5, 6, 7, 8, 9, 10] 3 = SixDet32S3_0_1_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 7 SixDet32M [1, 5, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet32M [0, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 1, 0)) (detFuel 7 SixDet32M [0, 1, 6, 7, 8, 9, 10] 4)) ([]))) = SixDet32S3_0_1_5_6_7_8_9_10Val
  rw [SixDet32S4_1_5_6_7_8_9_10, SixDet32S4_0_5_6_7_8_9_10, SixDet32S4_0_1_6_7_8_9_10]
  all_goals decide +kernel

def SixDet32S3_0_2_3_5_6_8_9_10Val : UPoly := [(3,[(-1,(-1,-1,0,0,0,0))]),(4,[(-12,(-1,-1,0,0,0,0)),(1,(0,-1,0,0,-1,0))]),(5,[(-52,(-1,-1,0,0,0,0)),(1,(0,-1,0,-1,-1,0)),(9,(0,-1,0,0,-1,0))]),(6,[(-1,(-1,-1,0,0,0,-1)),(-100,(-1,-1,0,0,0,0)),(-1,(-1,-1,0,0,0,1)),(6,(0,-1,0,-1,-1,0)),(26,(0,-1,0,0,-1,0))]),(7,[(-4,(-1,-1,0,0,0,-1)),(-83,(-1,-1,0,0,0,0)),(-4,(-1,-1,0,0,0,1)),(1,(0,-1,0,-1,-1,-1)),(10,(0,-1,0,-1,-1,0)),(1,(0,-1,0,0,-1,-1)),(27,(0,-1,0,0,-1,0)),(1,(0,-1,0,0,-1,1)),(1,(0,-1,1,-1,-1,0))]),(8,[(-4,(-1,-1,0,0,0,-1)),(-22,(-1,-1,0,0,0,0)),(-4,(-1,-1,0,0,0,1)),(2,(0,-1,0,-1,-1,-1)),(4,(0,-1,0,-1,-1,0)),(2,(0,-1,0,0,-1,-1)),(7,(0,-1,0,0,-1,0)),(2,(0,-1,0,0,-1,1)),(-1,(0,-1,1,-1,-1,-1)),(2,(0,-1,1,-1,-1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S3_0_2_3_5_6_8_9_10 : detFuel 8 SixDet32M [0, 2, 3, 5, 6, 8, 9, 10] 3 = SixDet32S3_0_2_3_5_6_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 7 SixDet32M [2, 3, 5, 6, 8, 9, 10] 4)) (addUP (mulEntry (Entry.diag 3) (detFuel 7 SixDet32M [0, 2, 5, 6, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 1, 0)) (detFuel 7 SixDet32M [0, 2, 3, 6, 8, 9, 10] 4))) ([]))) = SixDet32S3_0_2_3_5_6_8_9_10Val
  rw [SixDet32S4_2_3_5_6_8_9_10, SixDet32S4_0_2_5_6_8_9_10, SixDet32S4_0_2_3_6_8_9_10]
  all_goals decide +kernel

def SixDet32S3_0_2_4_5_6_8_9_10Val : UPoly := [(2,[(-1,(0,-1,0,0,0,0))]),(3,[(-14,(0,-1,0,0,0,0))]),(4,[(-1,(0,-1,0,-1,0,0)),(-74,(0,-1,0,0,0,0))]),(5,[(-7,(0,-1,0,-1,0,0)),(-1,(0,-1,0,0,0,-1)),(-187,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,0,1))]),(6,[(-1,(0,-1,0,-1,0,-1)),(-16,(0,-1,0,-1,0,0)),(-6,(0,-1,0,0,0,-1)),(-236,(0,-1,0,0,0,0)),(-6,(0,-1,0,0,0,1)),(-1,(0,-1,1,-1,0,0))]),(7,[(-3,(0,-1,0,-1,0,-1)),(-14,(0,-1,0,-1,0,0)),(-11,(0,-1,0,0,0,-1)),(-139,(0,-1,0,0,0,0)),(-11,(0,-1,0,0,0,1)),(1,(0,-1,1,-1,0,-1)),(-3,(0,-1,1,-1,0,0))]),(8,[(-2,(0,-1,0,-1,0,-1)),(-4,(0,-1,0,-1,0,0)),(-6,(0,-1,0,0,0,-1)),(-29,(0,-1,0,0,0,0)),(-6,(0,-1,0,0,0,1)),(1,(0,-1,1,-1,0,-1)),(-2,(0,-1,1,-1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S3_0_2_4_5_6_8_9_10 : detFuel 8 SixDet32M [0, 2, 4, 5, 6, 8, 9, 10] 3 = SixDet32S3_0_2_4_5_6_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 7 SixDet32M [2, 4, 5, 6, 8, 9, 10] 4)) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet32M [0, 2, 5, 6, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 1, 0)) (detFuel 7 SixDet32M [0, 2, 4, 6, 8, 9, 10] 4))) ([]))) = SixDet32S3_0_2_4_5_6_8_9_10Val
  rw [SixDet32S4_2_4_5_6_8_9_10, SixDet32S4_0_2_5_6_8_9_10, SixDet32S4_0_2_4_6_8_9_10]
  all_goals decide +kernel

def typedRowShape32_360 : LPoly := [(1,(0,-1,0,0,0,0))]
def typedRowShape32_361 : LPoly := [(14,(0,-1,0,0,0,0))]
def typedRowShape32_362 : LPoly := [(73,(0,-1,0,0,0,0)),(1,(0,-1,0,1,0,0))]
def typedRowShape32_363 : LPoly := [(1,(0,-1,-1,0,0,0)),(1,(0,-1,0,0,0,-1)),(178,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(7,(0,-1,0,1,0,0)),(1,(0,-1,1,0,0,0))]
def typedRowShape32_364 : LPoly := [(6,(0,-1,-1,0,0,0)),(1,(0,-1,-1,1,0,0)),(5,(0,-1,0,0,0,-1)),(206,(0,-1,0,0,0,0)),(5,(0,-1,0,0,0,1)),(16,(0,-1,0,1,0,0)),(1,(0,-1,0,1,0,1)),(6,(0,-1,1,0,0,0))]
def typedRowShape32_365 : LPoly := [(10,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1)),(3,(0,-1,-1,1,0,0)),(-1,(0,-1,-1,1,0,1)),(7,(0,-1,0,0,0,-1)),(99,(0,-1,0,0,0,0)),(7,(0,-1,0,0,0,1)),(14,(0,-1,0,1,0,0)),(3,(0,-1,0,1,0,1)),(1,(0,-1,1,0,0,-1)),(10,(0,-1,1,0,0,0))]
def typedRowShape32_366 : LPoly := [(4,(0,-1,-1,0,0,0)),(2,(0,-1,-1,0,0,1)),(2,(0,-1,-1,1,0,0)),(-1,(0,-1,-1,1,0,1)),(2,(0,-1,0,0,0,-1)),(13,(0,-1,0,0,0,0)),(2,(0,-1,0,0,0,1)),(4,(0,-1,0,1,0,0)),(2,(0,-1,0,1,0,1)),(2,(0,-1,1,0,0,-1)),(4,(0,-1,1,0,0,0))]
def SixDet32S3_0_2_5_6_7_8_9_10Val : UPoly := [(2,typedRowShape32_360),(3,typedRowShape32_361),(4,typedRowShape32_362),(5,typedRowShape32_363),(6,typedRowShape32_364),(7,typedRowShape32_365),(8,typedRowShape32_366)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S3_0_2_5_6_7_8_9_10 : detFuel 8 SixDet32M [0, 2, 5, 6, 7, 8, 9, 10] 3 = SixDet32S3_0_2_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 7 SixDet32M [2, 5, 6, 7, 8, 9, 10] 4)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 1, 0)) (detFuel 7 SixDet32M [0, 2, 6, 7, 8, 9, 10] 4)) ([])) = SixDet32S3_0_2_5_6_7_8_9_10Val
  rw [SixDet32S4_2_5_6_7_8_9_10, SixDet32S4_0_2_6_7_8_9_10]
  all_goals decide +kernel

def typedRowShape32_367 : LPoly := [(1,(-1,-1,0,0,0,0))]
def typedRowShape32_368 : LPoly := [(-1,(-1,-1,0,-1,0,0)),(12,(-1,-1,0,0,0,0)),(-1,(0,-1,0,-1,-1,0)),(-1,(0,-1,0,0,-1,0))]
def typedRowShape32_369 : LPoly := [(-7,(-1,-1,0,-1,0,0)),(52,(-1,-1,0,0,0,0)),(-8,(0,-1,0,-1,-1,0)),(-9,(0,-1,0,0,-1,0))]
def typedRowShape32_370 : LPoly := [(-1,(-1,-1,0,-1,0,-1)),(-16,(-1,-1,0,-1,0,0)),(1,(-1,-1,0,0,0,-1)),(100,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,0,1)),(-1,(-1,-1,1,-1,0,0)),(-1,(0,-1,0,-1,-1,-1)),(-22,(0,-1,0,-1,-1,0)),(-26,(0,-1,0,0,-1,0)),(-1,(0,-1,1,-1,-1,0))]
def typedRowShape32_371 : LPoly := [(-3,(-1,-1,0,-1,0,-1)),(-14,(-1,-1,0,-1,0,0)),(4,(-1,-1,0,0,0,-1)),(83,(-1,-1,0,0,0,0)),(4,(-1,-1,0,0,0,1)),(1,(-1,-1,1,-1,0,-1)),(-3,(-1,-1,1,-1,0,0)),(-4,(0,-1,0,-1,-1,-1)),(-24,(0,-1,0,-1,-1,0)),(-1,(0,-1,0,0,-1,-1)),(-27,(0,-1,0,0,-1,0)),(-1,(0,-1,0,0,-1,1)),(1,(0,-1,1,-1,-1,-1)),(-4,(0,-1,1,-1,-1,0))]
def typedRowShape32_372 : LPoly := [(-2,(-1,-1,0,-1,0,-1)),(-4,(-1,-1,0,-1,0,0)),(4,(-1,-1,0,0,0,-1)),(22,(-1,-1,0,0,0,0)),(4,(-1,-1,0,0,0,1)),(1,(-1,-1,1,-1,0,-1)),(-2,(-1,-1,1,-1,0,0)),(-4,(0,-1,0,-1,-1,-1)),(-8,(0,-1,0,-1,-1,0)),(-2,(0,-1,0,0,-1,-1)),(-7,(0,-1,0,0,-1,0)),(-2,(0,-1,0,0,-1,1)),(2,(0,-1,1,-1,-1,-1)),(-4,(0,-1,1,-1,-1,0))]
def SixDet32S3_0_3_4_5_6_8_9_10Val : UPoly := [(3,typedRowShape32_367),(4,typedRowShape32_368),(5,typedRowShape32_369),(6,typedRowShape32_370),(7,typedRowShape32_371),(8,typedRowShape32_372)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S3_0_3_4_5_6_8_9_10 : detFuel 8 SixDet32M [0, 3, 4, 5, 6, 8, 9, 10] 3 = SixDet32S3_0_3_4_5_6_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 7 SixDet32M [3, 4, 5, 6, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 7 SixDet32M [0, 4, 5, 6, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet32M [0, 3, 5, 6, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 1, 0)) (detFuel 7 SixDet32M [0, 3, 4, 6, 8, 9, 10] 4))) ([])))) = SixDet32S3_0_3_4_5_6_8_9_10Val
  rw [SixDet32S4_3_4_5_6_8_9_10, SixDet32S4_0_4_5_6_8_9_10, SixDet32S4_0_3_5_6_8_9_10, SixDet32S4_0_3_4_6_8_9_10]
  all_goals decide +kernel

def typedRowShape32_373 : LPoly := [(1,(-1,-1,0,0,0,0))]
def typedRowShape32_374 : LPoly := [(15,(-1,-1,0,0,0,0)),(-1,(0,-1,0,0,-1,0))]
def typedRowShape32_375 : LPoly := [(85,(-1,-1,0,0,0,0)),(-12,(0,-1,0,0,-1,0))]
def typedRowShape32_376 : LPoly := [(1,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,0,0,-1)),(230,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,0,1)),(1,(-1,-1,1,0,0,0)),(-1,(0,-1,0,-1,-1,0)),(-50,(0,-1,0,0,-1,0))]
def typedRowShape32_377 : LPoly := [(6,(-1,-1,-1,0,0,0)),(6,(-1,-1,0,0,0,-1)),(306,(-1,-1,0,0,0,0)),(6,(-1,-1,0,0,0,1)),(6,(-1,-1,1,0,0,0)),(-1,(0,-1,-1,0,-1,0)),(-6,(0,-1,0,-1,-1,0)),(-1,(0,-1,0,0,-1,-1)),(-87,(0,-1,0,0,-1,0)),(-1,(0,-1,0,0,-1,1)),(-1,(0,-1,1,0,-1,0))]
def typedRowShape32_378 : LPoly := [(10,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,0,0,1)),(11,(-1,-1,0,0,0,-1)),(182,(-1,-1,0,0,0,0)),(11,(-1,-1,0,0,0,1)),(1,(-1,-1,1,0,0,-1)),(10,(-1,-1,1,0,0,0)),(-3,(0,-1,-1,0,-1,0)),(-1,(0,-1,0,-1,-1,-1)),(-10,(0,-1,0,-1,-1,0)),(-4,(0,-1,0,0,-1,-1)),(-58,(0,-1,0,0,-1,0)),(-4,(0,-1,0,0,-1,1)),(-1,(0,-1,1,-1,-1,0)),(-3,(0,-1,1,0,-1,0))]
def typedRowShape32_379 : LPoly := [(4,(-1,-1,-1,0,0,0)),(2,(-1,-1,-1,0,0,1)),(6,(-1,-1,0,0,0,-1)),(35,(-1,-1,0,0,0,0)),(6,(-1,-1,0,0,0,1)),(2,(-1,-1,1,0,0,-1)),(4,(-1,-1,1,0,0,0)),(-1,(0,-1,-1,0,-1,0)),(-1,(0,-1,-1,0,-1,1)),(-2,(0,-1,0,-1,-1,-1)),(-4,(0,-1,0,-1,-1,0)),(-3,(0,-1,0,0,-1,-1)),(-10,(0,-1,0,0,-1,0)),(-3,(0,-1,0,0,-1,1)),(1,(0,-1,1,-1,-1,-1)),(-2,(0,-1,1,-1,-1,0)),(-1,(0,-1,1,0,-1,-1)),(-1,(0,-1,1,0,-1,0))]
def SixDet32S3_0_3_5_6_7_8_9_10Val : UPoly := [(2,typedRowShape32_373),(3,typedRowShape32_374),(4,typedRowShape32_375),(5,typedRowShape32_376),(6,typedRowShape32_377),(7,typedRowShape32_378),(8,typedRowShape32_379)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S3_0_3_5_6_7_8_9_10 : detFuel 8 SixDet32M [0, 3, 5, 6, 7, 8, 9, 10] 3 = SixDet32S3_0_3_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 7 SixDet32M [3, 5, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 7 SixDet32M [0, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 1, 0)) (detFuel 7 SixDet32M [0, 3, 6, 7, 8, 9, 10] 4)) ([]))) = SixDet32S3_0_3_5_6_7_8_9_10Val
  rw [SixDet32S4_3_5_6_7_8_9_10, SixDet32S4_0_5_6_7_8_9_10, SixDet32S4_0_3_6_7_8_9_10]
  all_goals decide +kernel

def typedRowShape32_380 : LPoly := [(1,(0,-1,0,0,0,0))]
def typedRowShape32_381 : LPoly := [(18,(0,-1,0,0,0,0))]
def typedRowShape32_382 : LPoly := [(127,(0,-1,0,0,0,0))]
def typedRowShape32_383 : LPoly := [(1,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,0,0)),(1,(0,-1,0,0,0,-1)),(450,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(1,(0,-1,0,1,0,0)),(1,(0,-1,1,0,0,0))]
def typedRowShape32_384 : LPoly := [(9,(0,-1,-1,0,0,0)),(7,(0,-1,0,-1,0,0)),(9,(0,-1,0,0,0,-1)),(851,(0,-1,0,0,0,0)),(9,(0,-1,0,0,0,1)),(7,(0,-1,0,1,0,0)),(9,(0,-1,1,0,0,0))]
def typedRowShape32_385 : LPoly := [(26,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1)),(1,(0,-1,-1,1,0,0)),(1,(0,-1,0,-1,0,-1)),(16,(0,-1,0,-1,0,0)),(27,(0,-1,0,0,0,-1)),(839,(0,-1,0,0,0,0)),(27,(0,-1,0,0,0,1)),(16,(0,-1,0,1,0,0)),(1,(0,-1,0,1,0,1)),(1,(0,-1,1,-1,0,0)),(1,(0,-1,1,0,0,-1)),(26,(0,-1,1,0,0,0))]
def typedRowShape32_386 : LPoly := [(28,(0,-1,-1,0,0,0)),(5,(0,-1,-1,0,0,1)),(3,(0,-1,-1,1,0,0)),(-1,(0,-1,-1,1,0,1)),(3,(0,-1,0,-1,0,-1)),(14,(0,-1,0,-1,0,0)),(31,(0,-1,0,0,0,-1)),(384,(0,-1,0,0,0,0)),(31,(0,-1,0,0,0,1)),(14,(0,-1,0,1,0,0)),(3,(0,-1,0,1,0,1)),(-1,(0,-1,1,-1,0,-1)),(3,(0,-1,1,-1,0,0)),(5,(0,-1,1,0,0,-1)),(28,(0,-1,1,0,0,0))]
def typedRowShape32_387 : LPoly := [(9,(0,-1,-1,0,0,0)),(5,(0,-1,-1,0,0,1)),(2,(0,-1,-1,1,0,0)),(-1,(0,-1,-1,1,0,1)),(2,(0,-1,0,-1,0,-1)),(4,(0,-1,0,-1,0,0)),(11,(0,-1,0,0,0,-1)),(58,(0,-1,0,0,0,0)),(11,(0,-1,0,0,0,1)),(4,(0,-1,0,1,0,0)),(2,(0,-1,0,1,0,1)),(-1,(0,-1,1,-1,0,-1)),(2,(0,-1,1,-1,0,0)),(5,(0,-1,1,0,0,-1)),(9,(0,-1,1,0,0,0))]
def SixDet32S3_0_4_5_6_7_8_9_10Val : UPoly := [(1,typedRowShape32_380),(2,typedRowShape32_381),(3,typedRowShape32_382),(4,typedRowShape32_383),(5,typedRowShape32_384),(6,typedRowShape32_385),(7,typedRowShape32_386),(8,typedRowShape32_387)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S3_0_4_5_6_7_8_9_10 : detFuel 8 SixDet32M [0, 4, 5, 6, 7, 8, 9, 10] 3 = SixDet32S3_0_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 7 SixDet32M [4, 5, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet32M [0, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 1, 0)) (detFuel 7 SixDet32M [0, 4, 6, 7, 8, 9, 10] 4)) ([]))) = SixDet32S3_0_4_5_6_7_8_9_10Val
  rw [SixDet32S4_4_5_6_7_8_9_10, SixDet32S4_0_5_6_7_8_9_10, SixDet32S4_0_4_6_7_8_9_10]
  all_goals decide +kernel

def typedRowShape32_388 : LPoly := [(1,(-1,0,0,0,0,0))]
def typedRowShape32_389 : LPoly := [(14,(-1,0,0,0,0,0))]
def typedRowShape32_390 : LPoly := [(75,(-1,0,0,0,0,0)),(1,(0,0,0,0,-1,0))]
def typedRowShape32_391 : LPoly := [(1,(-1,0,0,0,0,-1)),(194,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1)),(1,(0,0,0,-1,-1,0)),(9,(0,0,0,0,-1,0))]
def typedRowShape32_392 : LPoly := [(6,(-1,0,0,0,0,-1)),(250,(-1,0,0,0,0,0)),(6,(-1,0,0,0,0,1)),(6,(0,0,0,-1,-1,0)),(26,(0,0,0,0,-1,0))]
def typedRowShape32_393 : LPoly := [(11,(-1,0,0,0,0,-1)),(147,(-1,0,0,0,0,0)),(11,(-1,0,0,0,0,1)),(1,(0,0,0,-1,-1,-1)),(10,(0,0,0,-1,-1,0)),(1,(0,0,0,0,-1,-1)),(27,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1)),(1,(0,0,1,-1,-1,0))]
def typedRowShape32_394 : LPoly := [(6,(-1,0,0,0,0,-1)),(29,(-1,0,0,0,0,0)),(6,(-1,0,0,0,0,1)),(2,(0,0,0,-1,-1,-1)),(4,(0,0,0,-1,-1,0)),(2,(0,0,0,0,-1,-1)),(7,(0,0,0,0,-1,0)),(2,(0,0,0,0,-1,1)),(-1,(0,0,1,-1,-1,-1)),(2,(0,0,1,-1,-1,0))]
def SixDet32S3_1_2_3_5_6_8_9_10Val : UPoly := [(2,typedRowShape32_388),(3,typedRowShape32_389),(4,typedRowShape32_390),(5,typedRowShape32_391),(6,typedRowShape32_392),(7,typedRowShape32_393),(8,typedRowShape32_394)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S3_1_2_3_5_6_8_9_10 : detFuel 8 SixDet32M [1, 2, 3, 5, 6, 8, 9, 10] 3 = SixDet32S3_1_2_3_5_6_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet32M [2, 3, 5, 6, 8, 9, 10] 4)) (addUP (mulEntry (Entry.diag 3) (detFuel 7 SixDet32M [1, 2, 5, 6, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 1, 0)) (detFuel 7 SixDet32M [1, 2, 3, 6, 8, 9, 10] 4))) ([]))) = SixDet32S3_1_2_3_5_6_8_9_10Val
  rw [SixDet32S4_2_3_5_6_8_9_10, SixDet32S4_1_2_5_6_8_9_10, SixDet32S4_1_2_3_6_8_9_10]
  all_goals decide +kernel

def typedRowShape32_395 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRowShape32_396 : LPoly := [(-13,(0,0,0,0,0,0))]
def typedRowShape32_397 : LPoly := [(-1,(-1,0,0,0,1,0)),(-1,(0,0,0,-1,0,0)),(-62,(0,0,0,0,0,0))]
def typedRowShape32_398 : LPoly := [(-9,(-1,0,0,0,1,0)),(-7,(0,0,0,-1,0,0)),(-1,(0,0,0,0,0,-1)),(-135,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1))]
def typedRowShape32_399 : LPoly := [(-26,(-1,0,0,0,1,0)),(-1,(0,0,0,-1,0,-1)),(-16,(0,0,0,-1,0,0)),(-5,(0,0,0,0,0,-1)),(-136,(0,0,0,0,0,0)),(-5,(0,0,0,0,0,1)),(-1,(0,0,1,-1,0,0))]
def typedRowShape32_400 : LPoly := [(-1,(-1,0,0,0,1,-1)),(-27,(-1,0,0,0,1,0)),(-1,(-1,0,0,0,1,1)),(-3,(0,0,0,-1,0,-1)),(-14,(0,0,0,-1,0,0)),(-7,(0,0,0,0,0,-1)),(-56,(0,0,0,0,0,0)),(-7,(0,0,0,0,0,1)),(1,(0,0,1,-1,0,-1)),(-3,(0,0,1,-1,0,0))]
def typedRowShape32_401 : LPoly := [(-2,(-1,0,0,0,1,-1)),(-7,(-1,0,0,0,1,0)),(-2,(-1,0,0,0,1,1)),(-2,(0,0,0,-1,0,-1)),(-4,(0,0,0,-1,0,0)),(-2,(0,0,0,0,0,-1)),(-7,(0,0,0,0,0,0)),(-2,(0,0,0,0,0,1)),(1,(0,0,1,-1,0,-1)),(-2,(0,0,1,-1,0,0))]
def SixDet32S3_1_2_4_5_6_8_9_10Val : UPoly := [(2,typedRowShape32_395),(3,typedRowShape32_396),(4,typedRowShape32_397),(5,typedRowShape32_398),(6,typedRowShape32_399),(7,typedRowShape32_400),(8,typedRowShape32_401)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S3_1_2_4_5_6_8_9_10 : detFuel 8 SixDet32M [1, 2, 4, 5, 6, 8, 9, 10] 3 = SixDet32S3_1_2_4_5_6_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet32M [2, 4, 5, 6, 8, 9, 10] 4)) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet32M [1, 2, 5, 6, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 1, 0)) (detFuel 7 SixDet32M [1, 2, 4, 6, 8, 9, 10] 4))) ([]))) = SixDet32S3_1_2_4_5_6_8_9_10Val
  rw [SixDet32S4_2_4_5_6_8_9_10, SixDet32S4_1_2_5_6_8_9_10, SixDet32S4_1_2_4_6_8_9_10]
  all_goals decide +kernel

def typedRowShape32_402 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRowShape32_403 : LPoly := [(14,(0,0,0,0,0,0))]
def typedRowShape32_404 : LPoly := [(73,(0,0,0,0,0,0)),(1,(0,0,0,1,0,0))]
def typedRowShape32_405 : LPoly := [(1,(-1,0,0,1,1,0)),(1,(0,0,-1,0,0,0)),(1,(0,0,0,0,0,-1)),(178,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(7,(0,0,0,1,0,0)),(1,(0,0,1,0,0,0))]
def typedRowShape32_406 : LPoly := [(6,(-1,0,0,1,1,0)),(6,(0,0,-1,0,0,0)),(1,(0,0,-1,1,0,0)),(5,(0,0,0,0,0,-1)),(206,(0,0,0,0,0,0)),(5,(0,0,0,0,0,1)),(16,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(6,(0,0,1,0,0,0))]
def typedRowShape32_407 : LPoly := [(1,(-1,0,-1,1,1,0)),(10,(-1,0,0,1,1,0)),(1,(-1,0,0,1,1,1)),(10,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(3,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,0,1)),(7,(0,0,0,0,0,-1)),(99,(0,0,0,0,0,0)),(7,(0,0,0,0,0,1)),(14,(0,0,0,1,0,0)),(3,(0,0,0,1,0,1)),(1,(0,0,1,0,0,-1)),(10,(0,0,1,0,0,0))]
def typedRowShape32_408 : LPoly := [(2,(-1,0,-1,1,1,0)),(-1,(-1,0,-1,1,1,1)),(4,(-1,0,0,1,1,0)),(2,(-1,0,0,1,1,1)),(4,(0,0,-1,0,0,0)),(2,(0,0,-1,0,0,1)),(2,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,0,1)),(2,(0,0,0,0,0,-1)),(13,(0,0,0,0,0,0)),(2,(0,0,0,0,0,1)),(4,(0,0,0,1,0,0)),(2,(0,0,0,1,0,1)),(2,(0,0,1,0,0,-1)),(4,(0,0,1,0,0,0))]
def SixDet32S3_1_2_5_6_7_8_9_10Val : UPoly := [(2,typedRowShape32_402),(3,typedRowShape32_403),(4,typedRowShape32_404),(5,typedRowShape32_405),(6,typedRowShape32_406),(7,typedRowShape32_407),(8,typedRowShape32_408)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S3_1_2_5_6_7_8_9_10 : detFuel 8 SixDet32M [1, 2, 5, 6, 7, 8, 9, 10] 3 = SixDet32S3_1_2_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet32M [2, 5, 6, 7, 8, 9, 10] 4)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 1, 0)) (detFuel 7 SixDet32M [1, 2, 6, 7, 8, 9, 10] 4)) ([])) = SixDet32S3_1_2_5_6_7_8_9_10Val
  rw [SixDet32S4_2_5_6_7_8_9_10, SixDet32S4_1_2_6_7_8_9_10]
  all_goals decide +kernel

def typedRowShape32_409 : LPoly := [(-1,(-1,0,0,0,0,0))]
def typedRowShape32_410 : LPoly := [(1,(-1,0,0,-1,0,0)),(-14,(-1,0,0,0,0,0))]
def typedRowShape32_411 : LPoly := [(9,(-1,0,0,-1,0,0)),(-75,(-1,0,0,0,0,0)),(-1,(0,0,0,-1,-1,0)),(-1,(0,0,0,0,-1,0))]
def typedRowShape32_412 : LPoly := [(1,(-1,0,0,-1,0,-1)),(29,(-1,0,0,-1,0,0)),(-1,(-1,0,0,0,0,-1)),(-194,(-1,0,0,0,0,0)),(-1,(-1,0,0,0,0,1)),(1,(-1,0,1,-1,0,0)),(-7,(0,0,0,-1,-1,0)),(-9,(0,0,0,0,-1,0))]
def typedRowShape32_413 : LPoly := [(5,(-1,0,0,-1,0,-1)),(40,(-1,0,0,-1,0,0)),(-6,(-1,0,0,0,0,-1)),(-250,(-1,0,0,0,0,0)),(-6,(-1,0,0,0,0,1)),(-1,(-1,0,1,-1,0,-1)),(5,(-1,0,1,-1,0,0)),(-1,(0,0,0,-1,-1,-1)),(-16,(0,0,0,-1,-1,0)),(-26,(0,0,0,0,-1,0)),(-1,(0,0,1,-1,-1,0))]
def typedRowShape32_414 : LPoly := [(7,(-1,0,0,-1,0,-1)),(22,(-1,0,0,-1,0,0)),(-11,(-1,0,0,0,0,-1)),(-147,(-1,0,0,0,0,0)),(-11,(-1,0,0,0,0,1)),(-3,(-1,0,1,-1,0,-1)),(7,(-1,0,1,-1,0,0)),(-3,(0,0,0,-1,-1,-1)),(-14,(0,0,0,-1,-1,0)),(-1,(0,0,0,0,-1,-1)),(-27,(0,0,0,0,-1,0)),(-1,(0,0,0,0,-1,1)),(1,(0,0,1,-1,-1,-1)),(-3,(0,0,1,-1,-1,0))]
def typedRowShape32_415 : LPoly := [(2,(-1,0,0,-1,0,-1)),(4,(-1,0,0,-1,0,0)),(-6,(-1,0,0,0,0,-1)),(-29,(-1,0,0,0,0,0)),(-6,(-1,0,0,0,0,1)),(-1,(-1,0,1,-1,0,-1)),(2,(-1,0,1,-1,0,0)),(-2,(0,0,0,-1,-1,-1)),(-4,(0,0,0,-1,-1,0)),(-2,(0,0,0,0,-1,-1)),(-7,(0,0,0,0,-1,0)),(-2,(0,0,0,0,-1,1)),(1,(0,0,1,-1,-1,-1)),(-2,(0,0,1,-1,-1,0))]
def SixDet32S3_1_3_4_5_6_8_9_10Val : UPoly := [(2,typedRowShape32_409),(3,typedRowShape32_410),(4,typedRowShape32_411),(5,typedRowShape32_412),(6,typedRowShape32_413),(7,typedRowShape32_414),(8,typedRowShape32_415)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S3_1_3_4_5_6_8_9_10 : detFuel 8 SixDet32M [1, 3, 4, 5, 6, 8, 9, 10] 3 = SixDet32S3_1_3_4_5_6_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet32M [3, 4, 5, 6, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 7 SixDet32M [1, 4, 5, 6, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet32M [1, 3, 5, 6, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 1, 0)) (detFuel 7 SixDet32M [1, 3, 4, 6, 8, 9, 10] 4))) ([])))) = SixDet32S3_1_3_4_5_6_8_9_10Val
  rw [SixDet32S4_3_4_5_6_8_9_10, SixDet32S4_1_4_5_6_8_9_10, SixDet32S4_1_3_5_6_8_9_10, SixDet32S4_1_3_4_6_8_9_10]
  all_goals decide +kernel

def typedRowShape32_416 : LPoly := [(-1,(-1,0,0,0,0,0))]
def typedRowShape32_417 : LPoly := [(-17,(-1,0,0,0,0,0))]
def typedRowShape32_418 : LPoly := [(-114,(-1,0,0,0,0,0)),(-1,(0,0,0,0,-1,0))]
def typedRowShape32_419 : LPoly := [(-1,(-1,0,-1,0,0,0)),(-1,(-1,0,0,0,0,-1)),(-387,(-1,0,0,0,0,0)),(-1,(-1,0,0,0,0,1)),(-1,(-1,0,1,0,0,0)),(-12,(0,0,0,0,-1,0))]
def typedRowShape32_420 : LPoly := [(-8,(-1,0,-1,0,0,0)),(-8,(-1,0,0,0,0,-1)),(-706,(-1,0,0,0,0,0)),(-8,(-1,0,0,0,0,1)),(-8,(-1,0,1,0,0,0)),(-1,(0,0,0,-1,-1,0)),(-50,(0,0,0,0,-1,0))]
def typedRowShape32_421 : LPoly := [(-21,(-1,0,-1,0,0,0)),(-1,(-1,0,-1,0,0,1)),(-22,(-1,0,0,0,0,-1)),(-674,(-1,0,0,0,0,0)),(-22,(-1,0,0,0,0,1)),(-1,(-1,0,1,0,0,-1)),(-21,(-1,0,1,0,0,0)),(-1,(0,0,-1,0,-1,0)),(-6,(0,0,0,-1,-1,0)),(-1,(0,0,0,0,-1,-1)),(-87,(0,0,0,0,-1,0)),(-1,(0,0,0,0,-1,1)),(-1,(0,0,1,0,-1,0))]
def typedRowShape32_422 : LPoly := [(-20,(-1,0,-1,0,0,0)),(-4,(-1,0,-1,0,0,1)),(-24,(-1,0,0,0,0,-1)),(-300,(-1,0,0,0,0,0)),(-24,(-1,0,0,0,0,1)),(-4,(-1,0,1,0,0,-1)),(-20,(-1,0,1,0,0,0)),(-3,(0,0,-1,0,-1,0)),(-1,(0,0,0,-1,-1,-1)),(-10,(0,0,0,-1,-1,0)),(-4,(0,0,0,0,-1,-1)),(-58,(0,0,0,0,-1,0)),(-4,(0,0,0,0,-1,1)),(-1,(0,0,1,-1,-1,0)),(-3,(0,0,1,0,-1,0))]
def typedRowShape32_423 : LPoly := [(-5,(-1,0,-1,0,0,0)),(-3,(-1,0,-1,0,0,1)),(-9,(-1,0,0,0,0,-1)),(-45,(-1,0,0,0,0,0)),(-9,(-1,0,0,0,0,1)),(-3,(-1,0,1,0,0,-1)),(-5,(-1,0,1,0,0,0)),(-1,(0,0,-1,0,-1,0)),(-1,(0,0,-1,0,-1,1)),(-2,(0,0,0,-1,-1,-1)),(-4,(0,0,0,-1,-1,0)),(-3,(0,0,0,0,-1,-1)),(-10,(0,0,0,0,-1,0)),(-3,(0,0,0,0,-1,1)),(1,(0,0,1,-1,-1,-1)),(-2,(0,0,1,-1,-1,0)),(-1,(0,0,1,0,-1,-1)),(-1,(0,0,1,0,-1,0))]
def SixDet32S3_1_3_5_6_7_8_9_10Val : UPoly := [(1,typedRowShape32_416),(2,typedRowShape32_417),(3,typedRowShape32_418),(4,typedRowShape32_419),(5,typedRowShape32_420),(6,typedRowShape32_421),(7,typedRowShape32_422),(8,typedRowShape32_423)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S3_1_3_5_6_7_8_9_10 : detFuel 8 SixDet32M [1, 3, 5, 6, 7, 8, 9, 10] 3 = SixDet32S3_1_3_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet32M [3, 5, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 7 SixDet32M [1, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 1, 0)) (detFuel 7 SixDet32M [1, 3, 6, 7, 8, 9, 10] 4)) ([]))) = SixDet32S3_1_3_5_6_7_8_9_10Val
  rw [SixDet32S4_3_5_6_7_8_9_10, SixDet32S4_1_5_6_7_8_9_10, SixDet32S4_1_3_6_7_8_9_10]
  all_goals decide +kernel

def typedRowShape32_424 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRowShape32_425 : LPoly := [(17,(0,0,0,0,0,0))]
def typedRowShape32_426 : LPoly := [(1,(-1,0,0,0,1,0)),(112,(0,0,0,0,0,0))]
def typedRowShape32_427 : LPoly := [(12,(-1,0,0,0,1,0)),(1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,-1)),(365,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(1,(0,0,0,1,0,0)),(1,(0,0,1,0,0,0))]
def typedRowShape32_428 : LPoly := [(50,(-1,0,0,0,1,0)),(1,(-1,0,0,1,1,0)),(8,(0,0,-1,0,0,0)),(7,(0,0,0,-1,0,0)),(8,(0,0,0,0,0,-1)),(621,(0,0,0,0,0,0)),(8,(0,0,0,0,0,1)),(7,(0,0,0,1,0,0)),(8,(0,0,1,0,0,0))]
def typedRowShape32_429 : LPoly := [(1,(-1,0,-1,0,1,0)),(1,(-1,0,0,0,1,-1)),(87,(-1,0,0,0,1,0)),(1,(-1,0,0,0,1,1)),(6,(-1,0,0,1,1,0)),(1,(-1,0,1,0,1,0)),(20,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(1,(0,0,-1,1,0,0)),(1,(0,0,0,-1,0,-1)),(16,(0,0,0,-1,0,0)),(21,(0,0,0,0,0,-1)),(533,(0,0,0,0,0,0)),(21,(0,0,0,0,0,1)),(16,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(1,(0,0,1,-1,0,0)),(1,(0,0,1,0,0,-1)),(20,(0,0,1,0,0,0))]
def typedRowShape32_430 : LPoly := [(3,(-1,0,-1,0,1,0)),(1,(-1,0,-1,1,1,0)),(4,(-1,0,0,0,1,-1)),(58,(-1,0,0,0,1,0)),(4,(-1,0,0,0,1,1)),(10,(-1,0,0,1,1,0)),(1,(-1,0,0,1,1,1)),(3,(-1,0,1,0,1,0)),(18,(0,0,-1,0,0,0)),(4,(0,0,-1,0,0,1)),(3,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,0,1)),(3,(0,0,0,-1,0,-1)),(14,(0,0,0,-1,0,0)),(20,(0,0,0,0,0,-1)),(202,(0,0,0,0,0,0)),(20,(0,0,0,0,0,1)),(14,(0,0,0,1,0,0)),(3,(0,0,0,1,0,1)),(-1,(0,0,1,-1,0,-1))]
def typedRowShape32_431 : LPoly := [(3,(0,0,1,-1,0,0)),(4,(0,0,1,0,0,-1)),(18,(0,0,1,0,0,0))]
def typedRowShape32_432 : LPoly := (typedRowShape32_430++typedRowShape32_431)
def typedRowShape32_433 : LPoly := [(1,(-1,0,-1,0,1,0)),(1,(-1,0,-1,0,1,1)),(2,(-1,0,-1,1,1,0)),(-1,(-1,0,-1,1,1,1)),(3,(-1,0,0,0,1,-1)),(10,(-1,0,0,0,1,0)),(3,(-1,0,0,0,1,1)),(4,(-1,0,0,1,1,0)),(2,(-1,0,0,1,1,1)),(1,(-1,0,1,0,1,-1)),(1,(-1,0,1,0,1,0)),(5,(0,0,-1,0,0,0)),(3,(0,0,-1,0,0,1)),(2,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,0,1)),(2,(0,0,0,-1,0,-1)),(4,(0,0,0,-1,0,0)),(5,(0,0,0,0,0,-1)),(23,(0,0,0,0,0,0)),(5,(0,0,0,0,0,1))]
def typedRowShape32_434 : LPoly := [(4,(0,0,0,1,0,0)),(2,(0,0,0,1,0,1)),(-1,(0,0,1,-1,0,-1)),(2,(0,0,1,-1,0,0)),(3,(0,0,1,0,0,-1)),(5,(0,0,1,0,0,0))]
def typedRowShape32_435 : LPoly := (typedRowShape32_433++typedRowShape32_434)
def SixDet32S3_1_4_5_6_7_8_9_10Val : UPoly := [(1,typedRowShape32_424),(2,typedRowShape32_425),(3,typedRowShape32_426),(4,typedRowShape32_427),(5,typedRowShape32_428),(6,typedRowShape32_429),(7,typedRowShape32_432),(8,typedRowShape32_435)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S3_1_4_5_6_7_8_9_10 : detFuel 8 SixDet32M [1, 4, 5, 6, 7, 8, 9, 10] 3 = SixDet32S3_1_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet32M [4, 5, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet32M [1, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 1, 0)) (detFuel 7 SixDet32M [1, 4, 6, 7, 8, 9, 10] 4)) ([]))) = SixDet32S3_1_4_5_6_7_8_9_10Val
  rw [SixDet32S4_4_5_6_7_8_9_10, SixDet32S4_1_5_6_7_8_9_10, SixDet32S4_1_4_6_7_8_9_10]
  all_goals decide +kernel

def typedRowShape32_436 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRowShape32_437 : LPoly := [(17,(0,0,0,0,0,0))]
def typedRowShape32_438 : LPoly := [(1,(0,0,0,-1,0,0)),(114,(0,0,0,0,0,0))]
def typedRowShape32_439 : LPoly := [(1,(-1,0,0,0,1,0)),(10,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,-1)),(385,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(1,(1,0,0,0,-1,0))]
def typedRowShape32_440 : LPoly := [(9,(-1,0,0,0,1,0)),(1,(0,0,0,-1,0,-1)),(36,(0,0,0,-1,0,0)),(9,(0,0,0,0,0,-1)),(693,(0,0,0,0,0,0)),(9,(0,0,0,0,0,1)),(1,(0,0,1,-1,0,0)),(1,(1,0,0,-1,-1,0)),(9,(1,0,0,0,-1,0))]
def typedRowShape32_441 : LPoly := [(26,(-1,0,0,0,1,0)),(6,(0,0,0,-1,0,-1)),(56,(0,0,0,-1,0,0)),(27,(0,0,0,0,0,-1)),(647,(0,0,0,0,0,0)),(27,(0,0,0,0,0,1)),(-1,(0,0,1,-1,0,-1)),(6,(0,0,1,-1,0,0)),(6,(1,0,0,-1,-1,0)),(26,(1,0,0,0,-1,0))]
def typedRowShape32_442 : LPoly := [(1,(-1,0,0,0,1,-1)),(27,(-1,0,0,0,1,0)),(1,(-1,0,0,0,1,1)),(10,(0,0,0,-1,0,-1)),(36,(0,0,0,-1,0,0)),(31,(0,0,0,0,0,-1)),(280,(0,0,0,0,0,0)),(31,(0,0,0,0,0,1)),(-4,(0,0,1,-1,0,-1)),(10,(0,0,1,-1,0,0)),(1,(1,0,0,-1,-1,-1)),(10,(1,0,0,-1,-1,0)),(1,(1,0,0,0,-1,-1)),(27,(1,0,0,0,-1,0)),(1,(1,0,0,0,-1,1)),(1,(1,0,1,-1,-1,0))]
def typedRowShape32_443 : LPoly := [(2,(-1,0,0,0,1,-1)),(7,(-1,0,0,0,1,0)),(2,(-1,0,0,0,1,1)),(4,(0,0,0,-1,0,-1)),(8,(0,0,0,-1,0,0)),(10,(0,0,0,0,0,-1)),(43,(0,0,0,0,0,0)),(10,(0,0,0,0,0,1)),(-2,(0,0,1,-1,0,-1)),(4,(0,0,1,-1,0,0)),(2,(1,0,0,-1,-1,-1)),(4,(1,0,0,-1,-1,0)),(2,(1,0,0,0,-1,-1)),(7,(1,0,0,0,-1,0)),(2,(1,0,0,0,-1,1)),(-1,(1,0,1,-1,-1,-1)),(2,(1,0,1,-1,-1,0))]
def SixDet32S3_2_3_4_5_6_8_9_10Val : UPoly := [(1,typedRowShape32_436),(2,typedRowShape32_437),(3,typedRowShape32_438),(4,typedRowShape32_439),(5,typedRowShape32_440),(6,typedRowShape32_441),(7,typedRowShape32_442),(8,typedRowShape32_443)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S3_2_3_4_5_6_8_9_10 : detFuel 8 SixDet32M [2, 3, 4, 5, 6, 8, 9, 10] 3 = SixDet32S3_2_3_4_5_6_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 3) (detFuel 7 SixDet32M [2, 4, 5, 6, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet32M [2, 3, 5, 6, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 1, 0)) (detFuel 7 SixDet32M [2, 3, 4, 6, 8, 9, 10] 4))) ([]))) = SixDet32S3_2_3_4_5_6_8_9_10Val
  rw [SixDet32S4_2_4_5_6_8_9_10, SixDet32S4_2_3_5_6_8_9_10, SixDet32S4_2_3_4_6_8_9_10]
  all_goals decide +kernel

def typedRowShape32_444 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRowShape32_445 : LPoly := [(-17,(0,0,0,0,0,0))]
def typedRowShape32_446 : LPoly := [(-114,(0,0,0,0,0,0)),(-1,(0,0,0,1,0,0))]
def typedRowShape32_447 : LPoly := [(-1,(0,0,-1,0,0,0)),(-1,(0,0,0,0,0,-1)),(-385,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(-10,(0,0,0,1,0,0)),(-1,(0,0,1,0,0,0))]
def typedRowShape32_448 : LPoly := [(-1,(-1,0,0,1,1,0)),(-9,(0,0,-1,0,0,0)),(-1,(0,0,-1,1,0,0)),(-8,(0,0,0,0,0,-1)),(-690,(0,0,0,0,0,0)),(-8,(0,0,0,0,0,1)),(-36,(0,0,0,1,0,0)),(-1,(0,0,0,1,0,1)),(-9,(0,0,1,0,0,0))]
def typedRowShape32_449 : LPoly := [(-6,(-1,0,0,1,1,0)),(-27,(0,0,-1,0,0,0)),(-1,(0,0,-1,0,0,1)),(-6,(0,0,-1,1,0,0)),(1,(0,0,-1,1,0,1)),(-21,(0,0,0,0,0,-1)),(-630,(0,0,0,0,0,0)),(-21,(0,0,0,0,0,1)),(-56,(0,0,0,1,0,0)),(-6,(0,0,0,1,0,1)),(-1,(0,0,1,0,0,-1)),(-27,(0,0,1,0,0,0))]
def typedRowShape32_450 : LPoly := [(-1,(-1,0,-1,1,1,0)),(-10,(-1,0,0,1,1,0)),(-1,(-1,0,0,1,1,1)),(-30,(0,0,-1,0,0,0)),(-5,(0,0,-1,0,0,1)),(-10,(0,0,-1,1,0,0)),(4,(0,0,-1,1,0,1)),(-20,(0,0,0,0,0,-1)),(-252,(0,0,0,0,0,0)),(-20,(0,0,0,0,0,1)),(-36,(0,0,0,1,0,0)),(-10,(0,0,0,1,0,1)),(-5,(0,0,1,0,0,-1)),(-30,(0,0,1,0,0,0))]
def typedRowShape32_451 : LPoly := [(-2,(-1,0,-1,1,1,0)),(1,(-1,0,-1,1,1,1)),(-4,(-1,0,0,1,1,0)),(-2,(-1,0,0,1,1,1)),(-9,(0,0,-1,0,0,0)),(-5,(0,0,-1,0,0,1)),(-4,(0,0,-1,1,0,0)),(2,(0,0,-1,1,0,1)),(-5,(0,0,0,0,0,-1)),(-29,(0,0,0,0,0,0)),(-5,(0,0,0,0,0,1)),(-8,(0,0,0,1,0,0)),(-4,(0,0,0,1,0,1)),(-5,(0,0,1,0,0,-1)),(-9,(0,0,1,0,0,0))]
def SixDet32S3_2_3_5_6_7_8_9_10Val : UPoly := [(1,typedRowShape32_444),(2,typedRowShape32_445),(3,typedRowShape32_446),(4,typedRowShape32_447),(5,typedRowShape32_448),(6,typedRowShape32_449),(7,typedRowShape32_450),(8,typedRowShape32_451)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S3_2_3_5_6_7_8_9_10 : detFuel 8 SixDet32M [2, 3, 5, 6, 7, 8, 9, 10] 3 = SixDet32S3_2_3_5_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 3) (detFuel 7 SixDet32M [2, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 1, 0)) (detFuel 7 SixDet32M [2, 3, 6, 7, 8, 9, 10] 4)) ([])) = SixDet32S3_2_3_5_6_7_8_9_10Val
  rw [SixDet32S4_2_5_6_7_8_9_10, SixDet32S4_2_3_6_7_8_9_10]
  all_goals decide +kernel

def typedRowShape32_452 : LPoly := [(-1,(1,0,0,0,0,0))]
def typedRowShape32_453 : LPoly := [(1,(0,0,0,0,1,0)),(-14,(1,0,0,0,0,0))]
def typedRowShape32_454 : LPoly := [(11,(0,0,0,0,1,0)),(-1,(0,0,0,1,1,0)),(-73,(1,0,0,0,0,0)),(-1,(1,0,0,1,0,0))]
def typedRowShape32_455 : LPoly := [(41,(0,0,0,0,1,0)),(-7,(0,0,0,1,1,0)),(-1,(1,0,-1,0,0,0)),(-1,(1,0,0,0,0,-1)),(-178,(1,0,0,0,0,0)),(-1,(1,0,0,0,0,1)),(-7,(1,0,0,1,0,0)),(-1,(1,0,1,0,0,0))]
def typedRowShape32_456 : LPoly := [(1,(0,0,-1,0,1,0)),(-1,(0,0,-1,1,1,0)),(1,(0,0,0,0,1,-1)),(61,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(-16,(0,0,0,1,1,0)),(-1,(0,0,0,1,1,1)),(1,(0,0,1,0,1,0)),(-6,(1,0,-1,0,0,0)),(-1,(1,0,-1,1,0,0)),(-5,(1,0,0,0,0,-1)),(-206,(1,0,0,0,0,0)),(-5,(1,0,0,0,0,1)),(-16,(1,0,0,1,0,0)),(-1,(1,0,0,1,0,1)),(-6,(1,0,1,0,0,0))]
def typedRowShape32_457 : LPoly := [(3,(0,0,-1,0,1,0)),(-3,(0,0,-1,1,1,0)),(1,(0,0,-1,1,1,1)),(3,(0,0,0,0,1,-1)),(31,(0,0,0,0,1,0)),(3,(0,0,0,0,1,1)),(-14,(0,0,0,1,1,0)),(-3,(0,0,0,1,1,1)),(3,(0,0,1,0,1,0)),(-10,(1,0,-1,0,0,0)),(-1,(1,0,-1,0,0,1)),(-3,(1,0,-1,1,0,0)),(1,(1,0,-1,1,0,1)),(-7,(1,0,0,0,0,-1)),(-99,(1,0,0,0,0,0)),(-7,(1,0,0,0,0,1)),(-14,(1,0,0,1,0,0)),(-3,(1,0,0,1,0,1)),(-1,(1,0,1,0,0,-1)),(-10,(1,0,1,0,0,0))]
def typedRowShape32_458 : LPoly := [(1,(0,0,-1,0,1,0)),(1,(0,0,-1,0,1,1)),(-2,(0,0,-1,1,1,0)),(1,(0,0,-1,1,1,1)),(1,(0,0,0,0,1,-1)),(3,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(-4,(0,0,0,1,1,0)),(-2,(0,0,0,1,1,1)),(1,(0,0,1,0,1,-1)),(1,(0,0,1,0,1,0)),(-4,(1,0,-1,0,0,0)),(-2,(1,0,-1,0,0,1)),(-2,(1,0,-1,1,0,0)),(1,(1,0,-1,1,0,1)),(-2,(1,0,0,0,0,-1)),(-13,(1,0,0,0,0,0)),(-2,(1,0,0,0,0,1)),(-4,(1,0,0,1,0,0)),(-2,(1,0,0,1,0,1))]
def typedRowShape32_459 : LPoly := [(-2,(1,0,1,0,0,-1)),(-4,(1,0,1,0,0,0))]
def typedRowShape32_460 : LPoly := (typedRowShape32_458++typedRowShape32_459)
def SixDet32S3_2_4_5_6_7_8_9_10Val : UPoly := [(2,typedRowShape32_452),(3,typedRowShape32_453),(4,typedRowShape32_454),(5,typedRowShape32_455),(6,typedRowShape32_456),(7,typedRowShape32_457),(8,typedRowShape32_460)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S3_2_4_5_6_7_8_9_10 : detFuel 8 SixDet32M [2, 4, 5, 6, 7, 8, 9, 10] 3 = SixDet32S3_2_4_5_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet32M [2, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 1, 0)) (detFuel 7 SixDet32M [2, 4, 6, 7, 8, 9, 10] 4)) ([])) = SixDet32S3_2_4_5_6_7_8_9_10Val
  rw [SixDet32S4_2_5_6_7_8_9_10, SixDet32S4_2_4_6_7_8_9_10]
  all_goals decide +kernel

def typedRowShape32_461 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRowShape32_462 : LPoly := [(21,(0,0,0,0,0,0))]
def typedRowShape32_463 : LPoly := [(179,(0,0,0,0,0,0))]
def typedRowShape32_464 : LPoly := [(1,(-1,0,0,0,1,0)),(1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,-1)),(800,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(1,(0,0,0,1,0,0)),(1,(0,0,1,0,0,0)),(1,(1,0,0,0,-1,0))]
def typedRowShape32_465 : LPoly := [(12,(-1,0,0,0,1,0)),(12,(0,0,-1,0,0,0)),(10,(0,0,0,-1,0,0)),(12,(0,0,0,0,0,-1)),(2019,(0,0,0,0,0,0)),(12,(0,0,0,0,0,1)),(10,(0,0,0,1,0,0)),(12,(0,0,1,0,0,0)),(12,(1,0,0,0,-1,0))]
def typedRowShape32_466 : LPoly := [(50,(-1,0,0,0,1,0)),(1,(-1,0,0,1,1,0)),(51,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(1,(0,0,-1,1,0,0)),(1,(0,0,0,-1,0,-1)),(36,(0,0,0,-1,0,0)),(52,(0,0,0,0,0,-1)),(2882,(0,0,0,0,0,0)),(52,(0,0,0,0,0,1)),(36,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(1,(0,0,1,-1,0,0)),(1,(0,0,1,0,0,-1)),(51,(0,0,1,0,0,0)),(1,(1,0,0,-1,-1,0)),(50,(1,0,0,0,-1,0))]
def typedRowShape32_467 : LPoly := [(1,(-1,0,-1,0,1,0)),(1,(-1,0,0,0,1,-1)),(87,(-1,0,0,0,1,0)),(1,(-1,0,0,0,1,1)),(6,(-1,0,0,1,1,0)),(1,(-1,0,1,0,1,0)),(93,(0,0,-1,0,0,0)),(8,(0,0,-1,0,0,1)),(6,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,0,1)),(6,(0,0,0,-1,0,-1)),(56,(0,0,0,-1,0,0)),(99,(0,0,0,0,0,-1)),(2202,(0,0,0,0,0,0)),(99,(0,0,0,0,0,1)),(56,(0,0,0,1,0,0)),(6,(0,0,0,1,0,1)),(-1,(0,0,1,-1,0,-1)),(6,(0,0,1,-1,0,0)),(8,(0,0,1,0,0,-1))]
def typedRowShape32_468 : LPoly := [(93,(0,0,1,0,0,0)),(1,(1,0,-1,0,-1,0)),(6,(1,0,0,-1,-1,0)),(1,(1,0,0,0,-1,-1)),(87,(1,0,0,0,-1,0)),(1,(1,0,0,0,-1,1)),(1,(1,0,1,0,-1,0))]
def typedRowShape32_469 : LPoly := (typedRowShape32_467++typedRowShape32_468)
def typedRowShape32_470 : LPoly := [(3,(-1,0,-1,0,1,0)),(1,(-1,0,-1,1,1,0)),(4,(-1,0,0,0,1,-1)),(58,(-1,0,0,0,1,0)),(4,(-1,0,0,0,1,1)),(10,(-1,0,0,1,1,0)),(1,(-1,0,0,1,1,1)),(3,(-1,0,1,0,1,0)),(69,(0,0,-1,0,0,0)),(18,(0,0,-1,0,0,1)),(10,(0,0,-1,1,0,0)),(-4,(0,0,-1,1,0,1)),(10,(0,0,0,-1,0,-1)),(36,(0,0,0,-1,0,0)),(79,(0,0,0,0,0,-1)),(788,(0,0,0,0,0,0)),(79,(0,0,0,0,0,1)),(36,(0,0,0,1,0,0)),(10,(0,0,0,1,0,1)),(-4,(0,0,1,-1,0,-1))]
def typedRowShape32_471 : LPoly := [(10,(0,0,1,-1,0,0)),(18,(0,0,1,0,0,-1)),(69,(0,0,1,0,0,0)),(3,(1,0,-1,0,-1,0)),(1,(1,0,0,-1,-1,-1)),(10,(1,0,0,-1,-1,0)),(4,(1,0,0,0,-1,-1)),(58,(1,0,0,0,-1,0)),(4,(1,0,0,0,-1,1)),(1,(1,0,1,-1,-1,0)),(3,(1,0,1,0,-1,0))]
def typedRowShape32_472 : LPoly := (typedRowShape32_470++typedRowShape32_471)
def typedRowShape32_473 : LPoly := [(1,(-1,0,-1,0,1,0)),(1,(-1,0,-1,0,1,1)),(2,(-1,0,-1,1,1,0)),(-1,(-1,0,-1,1,1,1)),(3,(-1,0,0,0,1,-1)),(10,(-1,0,0,0,1,0)),(3,(-1,0,0,0,1,1)),(4,(-1,0,0,1,1,0)),(2,(-1,0,0,1,1,1)),(1,(-1,0,1,0,1,-1)),(1,(-1,0,1,0,1,0)),(16,(0,0,-1,0,0,0)),(10,(0,0,-1,0,0,1)),(4,(0,0,-1,1,0,0)),(-2,(0,0,-1,1,0,1)),(4,(0,0,0,-1,0,-1)),(8,(0,0,0,-1,0,0)),(20,(0,0,0,0,0,-1)),(94,(0,0,0,0,0,0)),(20,(0,0,0,0,0,1))]
def typedRowShape32_474 : LPoly := [(8,(0,0,0,1,0,0)),(4,(0,0,0,1,0,1)),(-2,(0,0,1,-1,0,-1)),(4,(0,0,1,-1,0,0)),(10,(0,0,1,0,0,-1)),(16,(0,0,1,0,0,0)),(1,(1,0,-1,0,-1,0)),(1,(1,0,-1,0,-1,1)),(2,(1,0,0,-1,-1,-1)),(4,(1,0,0,-1,-1,0)),(3,(1,0,0,0,-1,-1)),(10,(1,0,0,0,-1,0)),(3,(1,0,0,0,-1,1)),(-1,(1,0,1,-1,-1,-1)),(2,(1,0,1,-1,-1,0)),(1,(1,0,1,0,-1,-1)),(1,(1,0,1,0,-1,0))]
def typedRowShape32_475 : LPoly := (typedRowShape32_473++typedRowShape32_474)
def SixDet32S3_3_4_5_6_7_8_9_10Val : UPoly := [(0,typedRowShape32_461),(1,typedRowShape32_462),(2,typedRowShape32_463),(3,typedRowShape32_464),(4,typedRowShape32_465),(5,typedRowShape32_466),(6,typedRowShape32_469),(7,typedRowShape32_472),(8,typedRowShape32_475)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S3_3_4_5_6_7_8_9_10 : detFuel 8 SixDet32M [3, 4, 5, 6, 7, 8, 9, 10] 3 = SixDet32S3_3_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.diag 3) (detFuel 7 SixDet32M [4, 5, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 7 SixDet32M [3, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 1, 0)) (detFuel 7 SixDet32M [3, 4, 6, 7, 8, 9, 10] 4)) ([]))) = SixDet32S3_3_4_5_6_7_8_9_10Val
  rw [SixDet32S4_4_5_6_7_8_9_10, SixDet32S4_3_5_6_7_8_9_10, SixDet32S4_3_4_6_7_8_9_10]
  all_goals decide +kernel

def typedRowShape32_476 : LPoly := [(1,(-1,-1,0,0,0,0))]
def typedRowShape32_477 : LPoly := [(17,(-1,-1,0,0,0,0)),(-1,(0,-1,0,0,0,0))]
def typedRowShape32_478 : LPoly := [(114,(-1,-1,0,0,0,0)),(-14,(0,-1,0,0,0,0))]
def typedRowShape32_479 : LPoly := [(1,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,0,0,-1)),(388,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,0,1)),(1,(-1,-1,1,0,0,0)),(-73,(0,-1,0,0,0,0)),(-1,(0,-1,0,1,0,0))]
def typedRowShape32_480 : LPoly := [(8,(-1,-1,-1,0,0,0)),(8,(-1,-1,0,0,0,-1)),(714,(-1,-1,0,0,0,0)),(8,(-1,-1,0,0,0,1)),(8,(-1,-1,1,0,0,0)),(-1,(0,-1,-1,0,0,0)),(-1,(0,-1,0,0,0,-1)),(-178,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,0,1)),(-7,(0,-1,0,1,0,0)),(-1,(0,-1,1,0,0,0))]
def typedRowShape32_481 : LPoly := [(22,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,0,0,1)),(22,(-1,-1,0,0,0,-1)),(694,(-1,-1,0,0,0,0)),(22,(-1,-1,0,0,0,1)),(1,(-1,-1,1,0,0,-1)),(22,(-1,-1,1,0,0,0)),(-6,(0,-1,-1,0,0,0)),(-1,(0,-1,-1,1,0,0)),(-5,(0,-1,0,0,0,-1)),(-206,(0,-1,0,0,0,0)),(-5,(0,-1,0,0,0,1)),(-16,(0,-1,0,1,0,0)),(-1,(0,-1,0,1,0,1)),(-6,(0,-1,1,0,0,0))]
def typedRowShape32_482 : LPoly := [(24,(-1,-1,-1,0,0,0)),(4,(-1,-1,-1,0,0,1)),(24,(-1,-1,0,0,0,-1)),(316,(-1,-1,0,0,0,0)),(24,(-1,-1,0,0,0,1)),(4,(-1,-1,1,0,0,-1)),(24,(-1,-1,1,0,0,0)),(-10,(0,-1,-1,0,0,0)),(-1,(0,-1,-1,0,0,1)),(-3,(0,-1,-1,1,0,0)),(1,(0,-1,-1,1,0,1)),(-7,(0,-1,0,0,0,-1)),(-99,(0,-1,0,0,0,0)),(-7,(0,-1,0,0,0,1)),(-14,(0,-1,0,1,0,0)),(-3,(0,-1,0,1,0,1)),(-1,(0,-1,1,0,0,-1)),(-10,(0,-1,1,0,0,0))]
def typedRowShape32_483 : LPoly := [(8,(-1,-1,-1,0,0,0)),(4,(-1,-1,-1,0,0,1)),(8,(-1,-1,0,0,0,-1)),(48,(-1,-1,0,0,0,0)),(8,(-1,-1,0,0,0,1)),(4,(-1,-1,1,0,0,-1)),(8,(-1,-1,1,0,0,0)),(-4,(0,-1,-1,0,0,0)),(-2,(0,-1,-1,0,0,1)),(-2,(0,-1,-1,1,0,0)),(1,(0,-1,-1,1,0,1)),(-2,(0,-1,0,0,0,-1)),(-13,(0,-1,0,0,0,0)),(-2,(0,-1,0,0,0,1)),(-4,(0,-1,0,1,0,0)),(-2,(0,-1,0,1,0,1)),(-2,(0,-1,1,0,0,-1)),(-4,(0,-1,1,0,0,0))]
def SixDet32S2_0_1_2_5_6_7_8_9_10Val : UPoly := [(2,typedRowShape32_476),(3,typedRowShape32_477),(4,typedRowShape32_478),(5,typedRowShape32_479),(6,typedRowShape32_480),(7,typedRowShape32_481),(8,typedRowShape32_482),(9,typedRowShape32_483)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S2_0_1_2_5_6_7_8_9_10 : detFuel 9 SixDet32M [0, 1, 2, 5, 6, 7, 8, 9, 10] 2 = SixDet32S2_0_1_2_5_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet32M [0, 2, 5, 6, 7, 8, 9, 10] 3))) (addUP (mulEntry (Entry.diag 2) (detFuel 8 SixDet32M [0, 1, 5, 6, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet32M [0, 1, 2, 5, 6, 8, 9, 10] 3))) ([]))) = SixDet32S2_0_1_2_5_6_7_8_9_10Val
  rw [SixDet32S3_0_2_5_6_7_8_9_10, SixDet32S3_0_1_5_6_7_8_9_10, SixDet32S3_0_1_2_5_6_8_9_10]
  all_goals decide +kernel

def typedRowShape32_484 : LPoly := [(-1,(0,-1,0,0,0,0))]
def typedRowShape32_485 : LPoly := [(1,(-1,-1,0,0,0,0)),(-18,(0,-1,0,0,0,0))]
def typedRowShape32_486 : LPoly := [(14,(-1,-1,0,0,0,0)),(-127,(0,-1,0,0,0,0))]
def typedRowShape32_487 : LPoly := [(1,(-1,-1,0,-1,0,0)),(73,(-1,-1,0,0,0,0)),(-1,(0,-1,-1,0,0,0)),(-1,(0,-1,0,-1,0,0)),(-1,(0,-1,0,0,0,-1)),(-450,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,0,1)),(-1,(0,-1,0,1,0,0)),(-1,(0,-1,1,0,0,0))]
def typedRowShape32_488 : LPoly := [(1,(-1,-1,-1,0,0,0)),(7,(-1,-1,0,-1,0,0)),(1,(-1,-1,0,0,0,-1)),(178,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,0,1)),(1,(-1,-1,1,0,0,0)),(-9,(0,-1,-1,0,0,0)),(-7,(0,-1,0,-1,0,0)),(-9,(0,-1,0,0,0,-1)),(-851,(0,-1,0,0,0,0)),(-9,(0,-1,0,0,0,1)),(-7,(0,-1,0,1,0,0)),(-9,(0,-1,1,0,0,0))]
def typedRowShape32_489 : LPoly := [(6,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,-1,0,-1)),(16,(-1,-1,0,-1,0,0)),(5,(-1,-1,0,0,0,-1)),(206,(-1,-1,0,0,0,0)),(5,(-1,-1,0,0,0,1)),(1,(-1,-1,1,-1,0,0)),(6,(-1,-1,1,0,0,0)),(-26,(0,-1,-1,0,0,0)),(-1,(0,-1,-1,0,0,1)),(-1,(0,-1,-1,1,0,0)),(-1,(0,-1,0,-1,0,-1)),(-16,(0,-1,0,-1,0,0)),(-27,(0,-1,0,0,0,-1)),(-839,(0,-1,0,0,0,0)),(-27,(0,-1,0,0,0,1)),(-16,(0,-1,0,1,0,0)),(-1,(0,-1,0,1,0,1)),(-1,(0,-1,1,-1,0,0)),(-1,(0,-1,1,0,0,-1))]
def typedRowShape32_490 : LPoly := [(-26,(0,-1,1,0,0,0))]
def typedRowShape32_491 : LPoly := (typedRowShape32_489++typedRowShape32_490)
def typedRowShape32_492 : LPoly := [(10,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,0,0,1)),(3,(-1,-1,0,-1,0,-1)),(14,(-1,-1,0,-1,0,0)),(7,(-1,-1,0,0,0,-1)),(99,(-1,-1,0,0,0,0)),(7,(-1,-1,0,0,0,1)),(-1,(-1,-1,1,-1,0,-1)),(3,(-1,-1,1,-1,0,0)),(1,(-1,-1,1,0,0,-1)),(10,(-1,-1,1,0,0,0)),(-28,(0,-1,-1,0,0,0)),(-5,(0,-1,-1,0,0,1)),(-3,(0,-1,-1,1,0,0)),(1,(0,-1,-1,1,0,1)),(-3,(0,-1,0,-1,0,-1)),(-14,(0,-1,0,-1,0,0)),(-31,(0,-1,0,0,0,-1)),(-384,(0,-1,0,0,0,0)),(-31,(0,-1,0,0,0,1))]
def typedRowShape32_493 : LPoly := [(-14,(0,-1,0,1,0,0)),(-3,(0,-1,0,1,0,1)),(1,(0,-1,1,-1,0,-1)),(-3,(0,-1,1,-1,0,0)),(-5,(0,-1,1,0,0,-1)),(-28,(0,-1,1,0,0,0))]
def typedRowShape32_494 : LPoly := (typedRowShape32_492++typedRowShape32_493)
def typedRowShape32_495 : LPoly := [(4,(-1,-1,-1,0,0,0)),(2,(-1,-1,-1,0,0,1)),(2,(-1,-1,0,-1,0,-1)),(4,(-1,-1,0,-1,0,0)),(2,(-1,-1,0,0,0,-1)),(13,(-1,-1,0,0,0,0)),(2,(-1,-1,0,0,0,1)),(-1,(-1,-1,1,-1,0,-1)),(2,(-1,-1,1,-1,0,0)),(2,(-1,-1,1,0,0,-1)),(4,(-1,-1,1,0,0,0)),(-9,(0,-1,-1,0,0,0)),(-5,(0,-1,-1,0,0,1)),(-2,(0,-1,-1,1,0,0)),(1,(0,-1,-1,1,0,1)),(-2,(0,-1,0,-1,0,-1)),(-4,(0,-1,0,-1,0,0)),(-11,(0,-1,0,0,0,-1)),(-58,(0,-1,0,0,0,0)),(-11,(0,-1,0,0,0,1))]
def typedRowShape32_496 : LPoly := [(-4,(0,-1,0,1,0,0)),(-2,(0,-1,0,1,0,1)),(1,(0,-1,1,-1,0,-1)),(-2,(0,-1,1,-1,0,0)),(-5,(0,-1,1,0,0,-1)),(-9,(0,-1,1,0,0,0))]
def typedRowShape32_497 : LPoly := (typedRowShape32_495++typedRowShape32_496)
def SixDet32S2_0_1_4_5_6_7_8_9_10Val : UPoly := [(2,typedRowShape32_484),(3,typedRowShape32_485),(4,typedRowShape32_486),(5,typedRowShape32_487),(6,typedRowShape32_488),(7,typedRowShape32_491),(8,typedRowShape32_494),(9,typedRowShape32_497)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S2_0_1_4_5_6_7_8_9_10 : detFuel 9 SixDet32M [0, 1, 4, 5, 6, 7, 8, 9, 10] 2 = SixDet32S2_0_1_4_5_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet32M [0, 4, 5, 6, 7, 8, 9, 10] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet32M [0, 1, 5, 6, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet32M [0, 1, 4, 5, 6, 8, 9, 10] 3))) ([]))) = SixDet32S2_0_1_4_5_6_7_8_9_10Val
  rw [SixDet32S3_0_4_5_6_7_8_9_10, SixDet32S3_0_1_5_6_7_8_9_10, SixDet32S3_0_1_4_5_6_8_9_10]
  all_goals decide +kernel

def typedRowShape32_498 : LPoly := [(-1,(-1,-1,0,0,0,0))]
def typedRowShape32_499 : LPoly := [(-17,(-1,-1,0,0,0,0)),(1,(0,-1,0,0,-1,0))]
def typedRowShape32_500 : LPoly := [(-114,(-1,-1,0,0,0,0)),(14,(0,-1,0,0,-1,0))]
def typedRowShape32_501 : LPoly := [(-1,(-1,-1,-1,0,0,0)),(-1,(-1,-1,0,0,0,-1)),(-388,(-1,-1,0,0,0,0)),(-1,(-1,-1,0,0,0,1)),(-1,(-1,-1,1,0,0,0)),(1,(0,-1,0,-1,-1,0)),(73,(0,-1,0,0,-1,0))]
def typedRowShape32_502 : LPoly := [(-8,(-1,-1,-1,0,0,0)),(-8,(-1,-1,0,0,0,-1)),(-714,(-1,-1,0,0,0,0)),(-8,(-1,-1,0,0,0,1)),(-8,(-1,-1,1,0,0,0)),(1,(0,-1,-1,0,-1,0)),(7,(0,-1,0,-1,-1,0)),(1,(0,-1,0,0,-1,-1)),(178,(0,-1,0,0,-1,0)),(1,(0,-1,0,0,-1,1)),(1,(0,-1,1,0,-1,0))]
def typedRowShape32_503 : LPoly := [(-22,(-1,-1,-1,0,0,0)),(-1,(-1,-1,-1,0,0,1)),(-22,(-1,-1,0,0,0,-1)),(-694,(-1,-1,0,0,0,0)),(-22,(-1,-1,0,0,0,1)),(-1,(-1,-1,1,0,0,-1)),(-22,(-1,-1,1,0,0,0)),(5,(0,-1,-1,0,-1,0)),(1,(0,-1,0,-1,-1,-1)),(16,(0,-1,0,-1,-1,0)),(6,(0,-1,0,0,-1,-1)),(206,(0,-1,0,0,-1,0)),(6,(0,-1,0,0,-1,1)),(1,(0,-1,1,-1,-1,0)),(5,(0,-1,1,0,-1,0))]
def typedRowShape32_504 : LPoly := [(-24,(-1,-1,-1,0,0,0)),(-4,(-1,-1,-1,0,0,1)),(-24,(-1,-1,0,0,0,-1)),(-316,(-1,-1,0,0,0,0)),(-24,(-1,-1,0,0,0,1)),(-4,(-1,-1,1,0,0,-1)),(-24,(-1,-1,1,0,0,0)),(7,(0,-1,-1,0,-1,0)),(1,(0,-1,-1,0,-1,1)),(3,(0,-1,0,-1,-1,-1)),(14,(0,-1,0,-1,-1,0)),(10,(0,-1,0,0,-1,-1)),(99,(0,-1,0,0,-1,0)),(10,(0,-1,0,0,-1,1)),(-1,(0,-1,1,-1,-1,-1)),(3,(0,-1,1,-1,-1,0)),(1,(0,-1,1,0,-1,-1)),(7,(0,-1,1,0,-1,0))]
def typedRowShape32_505 : LPoly := [(-8,(-1,-1,-1,0,0,0)),(-4,(-1,-1,-1,0,0,1)),(-8,(-1,-1,0,0,0,-1)),(-48,(-1,-1,0,0,0,0)),(-8,(-1,-1,0,0,0,1)),(-4,(-1,-1,1,0,0,-1)),(-8,(-1,-1,1,0,0,0)),(2,(0,-1,-1,0,-1,0)),(2,(0,-1,-1,0,-1,1)),(2,(0,-1,0,-1,-1,-1)),(4,(0,-1,0,-1,-1,0)),(4,(0,-1,0,0,-1,-1)),(13,(0,-1,0,0,-1,0)),(4,(0,-1,0,0,-1,1)),(-1,(0,-1,1,-1,-1,-1)),(2,(0,-1,1,-1,-1,0)),(2,(0,-1,1,0,-1,-1)),(2,(0,-1,1,0,-1,0))]
def SixDet32S2_0_2_3_5_6_7_8_9_10Val : UPoly := [(2,typedRowShape32_498),(3,typedRowShape32_499),(4,typedRowShape32_500),(5,typedRowShape32_501),(6,typedRowShape32_502),(7,typedRowShape32_503),(8,typedRowShape32_504),(9,typedRowShape32_505)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S2_0_2_3_5_6_7_8_9_10 : detFuel 9 SixDet32M [0, 2, 3, 5, 6, 7, 8, 9, 10] 2 = SixDet32S2_0_2_3_5_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 2) (detFuel 8 SixDet32M [0, 3, 5, 6, 7, 8, 9, 10] 3))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet32M [0, 2, 3, 5, 6, 8, 9, 10] 3))) ([])) = SixDet32S2_0_2_3_5_6_7_8_9_10Val
  rw [SixDet32S3_0_3_5_6_7_8_9_10, SixDet32S3_0_2_3_5_6_8_9_10]
  all_goals decide +kernel

def typedRowShape32_506 : LPoly := [(-1,(0,-1,0,0,0,0))]
def typedRowShape32_507 : LPoly := [(-20,(0,-1,0,0,0,0))]
def typedRowShape32_508 : LPoly := [(-161,(0,-1,0,0,0,0))]
def typedRowShape32_509 : LPoly := [(-1,(0,-1,-1,0,0,0)),(-1,(0,-1,0,-1,0,0)),(-1,(0,-1,0,0,0,-1)),(-676,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,0,1)),(-1,(0,-1,0,1,0,0)),(-1,(0,-1,1,0,0,0))]
def typedRowShape32_510 : LPoly := [(-11,(0,-1,-1,0,0,0)),(-8,(0,-1,0,-1,0,0)),(-11,(0,-1,0,0,0,-1)),(-1604,(0,-1,0,0,0,0)),(-11,(0,-1,0,0,0,1)),(-8,(0,-1,0,1,0,0)),(-11,(0,-1,1,0,0,0))]
def typedRowShape32_511 : LPoly := [(-43,(0,-1,-1,0,0,0)),(-1,(0,-1,-1,0,0,1)),(-1,(0,-1,-1,1,0,0)),(-1,(0,-1,0,-1,0,-1)),(-23,(0,-1,0,-1,0,0)),(-43,(0,-1,0,0,0,-1)),(-2176,(0,-1,0,0,0,0)),(-43,(0,-1,0,0,0,1)),(-23,(0,-1,0,1,0,0)),(-1,(0,-1,0,1,0,1)),(-1,(0,-1,1,-1,0,0)),(-1,(0,-1,1,0,0,-1)),(-43,(0,-1,1,0,0,0))]
def typedRowShape32_512 : LPoly := [(-74,(0,-1,-1,0,0,0)),(-7,(0,-1,-1,0,0,1)),(-4,(0,-1,-1,1,0,0)),(1,(0,-1,-1,1,0,1)),(-4,(0,-1,0,-1,0,-1)),(-30,(0,-1,0,-1,0,0)),(-74,(0,-1,0,0,0,-1)),(-1620,(0,-1,0,0,0,0)),(-74,(0,-1,0,0,0,1)),(-30,(0,-1,0,1,0,0)),(-4,(0,-1,0,1,0,1)),(1,(0,-1,1,-1,0,-1)),(-4,(0,-1,1,-1,0,0)),(-7,(0,-1,1,0,0,-1)),(-74,(0,-1,1,0,0,0))]
def typedRowShape32_513 : LPoly := [(-55,(0,-1,-1,0,0,0)),(-14,(0,-1,-1,0,0,1)),(-5,(0,-1,-1,1,0,0)),(2,(0,-1,-1,1,0,1)),(-5,(0,-1,0,-1,0,-1)),(-18,(0,-1,0,-1,0,0)),(-55,(0,-1,0,0,0,-1)),(-588,(0,-1,0,0,0,0)),(-55,(0,-1,0,0,0,1)),(-18,(0,-1,0,1,0,0)),(-5,(0,-1,0,1,0,1)),(2,(0,-1,1,-1,0,-1)),(-5,(0,-1,1,-1,0,0)),(-14,(0,-1,1,0,0,-1)),(-55,(0,-1,1,0,0,0))]
def typedRowShape32_514 : LPoly := [(-14,(0,-1,-1,0,0,0)),(-8,(0,-1,-1,0,0,1)),(-2,(0,-1,-1,1,0,0)),(1,(0,-1,-1,1,0,1)),(-2,(0,-1,0,-1,0,-1)),(-4,(0,-1,0,-1,0,0)),(-14,(0,-1,0,0,0,-1)),(-74,(0,-1,0,0,0,0)),(-14,(0,-1,0,0,0,1)),(-4,(0,-1,0,1,0,0)),(-2,(0,-1,0,1,0,1)),(1,(0,-1,1,-1,0,-1)),(-2,(0,-1,1,-1,0,0)),(-8,(0,-1,1,0,0,-1)),(-14,(0,-1,1,0,0,0))]
def SixDet32S2_0_2_4_5_6_7_8_9_10Val : UPoly := [(1,typedRowShape32_506),(2,typedRowShape32_507),(3,typedRowShape32_508),(4,typedRowShape32_509),(5,typedRowShape32_510),(6,typedRowShape32_511),(7,typedRowShape32_512),(8,typedRowShape32_513),(9,typedRowShape32_514)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S2_0_2_4_5_6_7_8_9_10 : detFuel 9 SixDet32M [0, 2, 4, 5, 6, 7, 8, 9, 10] 2 = SixDet32S2_0_2_4_5_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 2) (detFuel 8 SixDet32M [0, 4, 5, 6, 7, 8, 9, 10] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet32M [0, 2, 5, 6, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet32M [0, 2, 4, 5, 6, 8, 9, 10] 3))) ([]))) = SixDet32S2_0_2_4_5_6_7_8_9_10Val
  rw [SixDet32S3_0_4_5_6_7_8_9_10, SixDet32S3_0_2_5_6_7_8_9_10, SixDet32S3_0_2_4_5_6_8_9_10]
  all_goals decide +kernel

def typedRowShape32_515 : LPoly := [(1,(-1,-1,0,0,0,0))]
def typedRowShape32_516 : LPoly := [(14,(-1,-1,0,0,0,0)),(-1,(0,-1,0,0,-1,0))]
def typedRowShape32_517 : LPoly := [(1,(-1,-1,0,-1,0,0)),(73,(-1,-1,0,0,0,0)),(1,(0,-1,0,-1,-1,0)),(-11,(0,-1,0,0,-1,0))]
def typedRowShape32_518 : LPoly := [(1,(-1,-1,-1,0,0,0)),(7,(-1,-1,0,-1,0,0)),(1,(-1,-1,0,0,0,-1)),(178,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,0,1)),(1,(-1,-1,1,0,0,0)),(7,(0,-1,0,-1,-1,0)),(-41,(0,-1,0,0,-1,0))]
def typedRowShape32_519 : LPoly := [(6,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,-1,0,-1)),(16,(-1,-1,0,-1,0,0)),(5,(-1,-1,0,0,0,-1)),(206,(-1,-1,0,0,0,0)),(5,(-1,-1,0,0,0,1)),(1,(-1,-1,1,-1,0,0)),(6,(-1,-1,1,0,0,0)),(-1,(0,-1,-1,0,-1,0)),(1,(0,-1,0,-1,-1,-1)),(16,(0,-1,0,-1,-1,0)),(-1,(0,-1,0,0,-1,-1)),(-61,(0,-1,0,0,-1,0)),(-1,(0,-1,0,0,-1,1)),(1,(0,-1,1,-1,-1,0)),(-1,(0,-1,1,0,-1,0))]
def typedRowShape32_520 : LPoly := [(10,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,0,0,1)),(3,(-1,-1,0,-1,0,-1)),(14,(-1,-1,0,-1,0,0)),(7,(-1,-1,0,0,0,-1)),(99,(-1,-1,0,0,0,0)),(7,(-1,-1,0,0,0,1)),(-1,(-1,-1,1,-1,0,-1)),(3,(-1,-1,1,-1,0,0)),(1,(-1,-1,1,0,0,-1)),(10,(-1,-1,1,0,0,0)),(-3,(0,-1,-1,0,-1,0)),(3,(0,-1,0,-1,-1,-1)),(14,(0,-1,0,-1,-1,0)),(-3,(0,-1,0,0,-1,-1)),(-31,(0,-1,0,0,-1,0)),(-3,(0,-1,0,0,-1,1)),(-1,(0,-1,1,-1,-1,-1)),(3,(0,-1,1,-1,-1,0)),(-3,(0,-1,1,0,-1,0))]
def typedRowShape32_521 : LPoly := [(4,(-1,-1,-1,0,0,0)),(2,(-1,-1,-1,0,0,1)),(2,(-1,-1,0,-1,0,-1)),(4,(-1,-1,0,-1,0,0)),(2,(-1,-1,0,0,0,-1)),(13,(-1,-1,0,0,0,0)),(2,(-1,-1,0,0,0,1)),(-1,(-1,-1,1,-1,0,-1)),(2,(-1,-1,1,-1,0,0)),(2,(-1,-1,1,0,0,-1)),(4,(-1,-1,1,0,0,0)),(-1,(0,-1,-1,0,-1,0)),(-1,(0,-1,-1,0,-1,1)),(2,(0,-1,0,-1,-1,-1)),(4,(0,-1,0,-1,-1,0)),(-1,(0,-1,0,0,-1,-1)),(-3,(0,-1,0,0,-1,0)),(-1,(0,-1,0,0,-1,1)),(-1,(0,-1,1,-1,-1,-1)),(2,(0,-1,1,-1,-1,0))]
def typedRowShape32_522 : LPoly := [(-1,(0,-1,1,0,-1,-1)),(-1,(0,-1,1,0,-1,0))]
def typedRowShape32_523 : LPoly := (typedRowShape32_521++typedRowShape32_522)
def SixDet32S2_0_3_4_5_6_7_8_9_10Val : UPoly := [(3,typedRowShape32_515),(4,typedRowShape32_516),(5,typedRowShape32_517),(6,typedRowShape32_518),(7,typedRowShape32_519),(8,typedRowShape32_520),(9,typedRowShape32_523)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S2_0_3_4_5_6_7_8_9_10 : detFuel 9 SixDet32M [0, 3, 4, 5, 6, 7, 8, 9, 10] 2 = SixDet32S2_0_3_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet32M [0, 3, 5, 6, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet32M [0, 3, 4, 5, 6, 8, 9, 10] 3))) ([])) = SixDet32S2_0_3_4_5_6_7_8_9_10Val
  rw [SixDet32S3_0_3_5_6_7_8_9_10, SixDet32S3_0_3_4_5_6_8_9_10]
  all_goals decide +kernel

def typedRowShape32_524 : LPoly := [(1,(-1,0,0,0,0,0))]
def typedRowShape32_525 : LPoly := [(19,(-1,0,0,0,0,0)),(-1,(0,0,0,0,0,0))]
def typedRowShape32_526 : LPoly := [(147,(-1,0,0,0,0,0)),(1,(0,0,0,0,-1,0)),(-17,(0,0,0,0,0,0))]
def typedRowShape32_527 : LPoly := [(1,(-1,0,-1,0,0,0)),(1,(-1,0,0,0,0,-1)),(601,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1)),(1,(-1,0,1,0,0,0)),(14,(0,0,0,0,-1,0)),(-114,(0,0,0,0,0,0)),(-1,(0,0,0,1,0,0))]
def typedRowShape32_528 : LPoly := [(10,(-1,0,-1,0,0,0)),(10,(-1,0,0,0,0,-1)),(1405,(-1,0,0,0,0,0)),(10,(-1,0,0,0,0,1)),(10,(-1,0,1,0,0,0)),(-1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,-1,0)),(73,(0,0,0,0,-1,0)),(-1,(0,0,0,0,0,-1)),(-385,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(-10,(0,0,0,1,0,0)),(-1,(0,0,1,0,0,0))]
def typedRowShape32_529 : LPoly := [(37,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,0,1)),(37,(-1,0,0,0,0,-1)),(1892,(-1,0,0,0,0,0)),(37,(-1,0,0,0,0,1)),(-1,(-1,0,0,1,1,0)),(1,(-1,0,1,0,0,-1)),(37,(-1,0,1,0,0,0)),(1,(0,0,-1,0,-1,0)),(-9,(0,0,-1,0,0,0)),(-1,(0,0,-1,1,0,0)),(7,(0,0,0,-1,-1,0)),(1,(0,0,0,0,-1,-1)),(178,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1)),(-8,(0,0,0,0,0,-1)),(-690,(0,0,0,0,0,0)),(-8,(0,0,0,0,0,1)),(-36,(0,0,0,1,0,0)),(-1,(0,0,0,1,0,1))]
def typedRowShape32_530 : LPoly := [(1,(0,0,1,0,-1,0)),(-9,(0,0,1,0,0,0))]
def typedRowShape32_531 : LPoly := (typedRowShape32_529++typedRowShape32_530)
def typedRowShape32_532 : LPoly := [(62,(-1,0,-1,0,0,0)),(6,(-1,0,-1,0,0,1)),(62,(-1,0,0,0,0,-1)),(1398,(-1,0,0,0,0,0)),(62,(-1,0,0,0,0,1)),(-6,(-1,0,0,1,1,0)),(6,(-1,0,1,0,0,-1)),(62,(-1,0,1,0,0,0)),(5,(0,0,-1,0,-1,0)),(-27,(0,0,-1,0,0,0)),(-1,(0,0,-1,0,0,1)),(-6,(0,0,-1,1,0,0)),(1,(0,0,-1,1,0,1)),(1,(0,0,0,-1,-1,-1)),(16,(0,0,0,-1,-1,0)),(6,(0,0,0,0,-1,-1)),(206,(0,0,0,0,-1,0)),(6,(0,0,0,0,-1,1)),(-21,(0,0,0,0,0,-1)),(-630,(0,0,0,0,0,0))]
def typedRowShape32_533 : LPoly := [(-21,(0,0,0,0,0,1)),(-56,(0,0,0,1,0,0)),(-6,(0,0,0,1,0,1)),(1,(0,0,1,-1,-1,0)),(5,(0,0,1,0,-1,0)),(-1,(0,0,1,0,0,-1)),(-27,(0,0,1,0,0,0))]
def typedRowShape32_534 : LPoly := (typedRowShape32_532++typedRowShape32_533)
def typedRowShape32_535 : LPoly := [(45,(-1,0,-1,0,0,0)),(11,(-1,0,-1,0,0,1)),(-1,(-1,0,-1,1,1,0)),(46,(-1,0,0,0,0,-1)),(498,(-1,0,0,0,0,0)),(46,(-1,0,0,0,0,1)),(-10,(-1,0,0,1,1,0)),(-1,(-1,0,0,1,1,1)),(11,(-1,0,1,0,0,-1)),(45,(-1,0,1,0,0,0)),(7,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,-1,1)),(-30,(0,0,-1,0,0,0)),(-5,(0,0,-1,0,0,1)),(-10,(0,0,-1,1,0,0)),(4,(0,0,-1,1,0,1)),(3,(0,0,0,-1,-1,-1)),(14,(0,0,0,-1,-1,0)),(10,(0,0,0,0,-1,-1)),(99,(0,0,0,0,-1,0))]
def typedRowShape32_536 : LPoly := [(10,(0,0,0,0,-1,1)),(-20,(0,0,0,0,0,-1)),(-252,(0,0,0,0,0,0)),(-20,(0,0,0,0,0,1)),(-36,(0,0,0,1,0,0)),(-10,(0,0,0,1,0,1)),(-1,(0,0,1,-1,-1,-1)),(3,(0,0,1,-1,-1,0)),(1,(0,0,1,0,-1,-1)),(7,(0,0,1,0,-1,0)),(-5,(0,0,1,0,0,-1)),(-30,(0,0,1,0,0,0))]
def typedRowShape32_537 : LPoly := (typedRowShape32_535++typedRowShape32_536)
def typedRowShape32_538 : LPoly := [(10,(-1,0,-1,0,0,0)),(6,(-1,0,-1,0,0,1)),(-2,(-1,0,-1,1,1,0)),(1,(-1,0,-1,1,1,1)),(12,(-1,0,0,0,0,-1)),(61,(-1,0,0,0,0,0)),(12,(-1,0,0,0,0,1)),(-4,(-1,0,0,1,1,0)),(-2,(-1,0,0,1,1,1)),(6,(-1,0,1,0,0,-1)),(10,(-1,0,1,0,0,0)),(2,(0,0,-1,0,-1,0)),(2,(0,0,-1,0,-1,1)),(-9,(0,0,-1,0,0,0)),(-5,(0,0,-1,0,0,1)),(-4,(0,0,-1,1,0,0)),(2,(0,0,-1,1,0,1)),(2,(0,0,0,-1,-1,-1)),(4,(0,0,0,-1,-1,0)),(4,(0,0,0,0,-1,-1))]
def typedRowShape32_539 : LPoly := [(13,(0,0,0,0,-1,0)),(4,(0,0,0,0,-1,1)),(-5,(0,0,0,0,0,-1)),(-29,(0,0,0,0,0,0)),(-5,(0,0,0,0,0,1)),(-8,(0,0,0,1,0,0)),(-4,(0,0,0,1,0,1)),(-1,(0,0,1,-1,-1,-1)),(2,(0,0,1,-1,-1,0)),(2,(0,0,1,0,-1,-1)),(2,(0,0,1,0,-1,0)),(-5,(0,0,1,0,0,-1)),(-9,(0,0,1,0,0,0))]
def typedRowShape32_540 : LPoly := (typedRowShape32_538++typedRowShape32_539)
def SixDet32S2_1_2_3_5_6_7_8_9_10Val : UPoly := [(1,typedRowShape32_524),(2,typedRowShape32_525),(3,typedRowShape32_526),(4,typedRowShape32_527),(5,typedRowShape32_528),(6,typedRowShape32_531),(7,typedRowShape32_534),(8,typedRowShape32_537),(9,typedRowShape32_540)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S2_1_2_3_5_6_7_8_9_10 : detFuel 9 SixDet32M [1, 2, 3, 5, 6, 7, 8, 9, 10] 2 = SixDet32S2_1_2_3_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet32M [2, 3, 5, 6, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.diag 2) (detFuel 8 SixDet32M [1, 3, 5, 6, 7, 8, 9, 10] 3))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet32M [1, 2, 3, 5, 6, 8, 9, 10] 3))) ([]))) = SixDet32S2_1_2_3_5_6_7_8_9_10Val
  rw [SixDet32S3_2_3_5_6_7_8_9_10, SixDet32S3_1_3_5_6_7_8_9_10, SixDet32S3_1_2_3_5_6_8_9_10]
  all_goals decide +kernel

def typedRowShape32_541 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRowShape32_542 : LPoly := [(-19,(0,0,0,0,0,0))]
def typedRowShape32_543 : LPoly := [(-1,(-1,0,0,0,1,0)),(-144,(0,0,0,0,0,0)),(-1,(1,0,0,0,0,0))]
def typedRowShape32_544 : LPoly := [(-14,(-1,0,0,0,1,0)),(-1,(0,0,-1,0,0,0)),(-1,(0,0,0,-1,0,0)),(-1,(0,0,0,0,0,-1)),(-562,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(1,(0,0,0,0,1,0)),(-1,(0,0,0,1,0,0)),(-1,(0,0,1,0,0,0)),(-14,(1,0,0,0,0,0))]
def typedRowShape32_545 : LPoly := [(-73,(-1,0,0,0,1,0)),(-1,(-1,0,0,1,1,0)),(-10,(0,0,-1,0,0,0)),(-8,(0,0,0,-1,0,0)),(-10,(0,0,0,0,0,-1)),(-1216,(0,0,0,0,0,0)),(-10,(0,0,0,0,0,1)),(11,(0,0,0,0,1,0)),(-8,(0,0,0,1,0,0)),(-1,(0,0,0,1,1,0)),(-10,(0,0,1,0,0,0)),(-73,(1,0,0,0,0,0)),(-1,(1,0,0,1,0,0))]
def typedRowShape32_546 : LPoly := [(-1,(-1,0,-1,0,1,0)),(-1,(-1,0,0,0,1,-1)),(-178,(-1,0,0,0,1,0)),(-1,(-1,0,0,0,1,1)),(-7,(-1,0,0,1,1,0)),(-1,(-1,0,1,0,1,0)),(-35,(0,0,-1,0,0,0)),(-1,(0,0,-1,0,0,1)),(-1,(0,0,-1,1,0,0)),(-1,(0,0,0,-1,0,-1)),(-23,(0,0,0,-1,0,0)),(-35,(0,0,0,0,0,-1)),(-1462,(0,0,0,0,0,0)),(-35,(0,0,0,0,0,1)),(41,(0,0,0,0,1,0)),(-23,(0,0,0,1,0,0)),(-1,(0,0,0,1,0,1)),(-7,(0,0,0,1,1,0)),(-1,(0,0,1,-1,0,0)),(-1,(0,0,1,0,0,-1))]
def typedRowShape32_547 : LPoly := [(-35,(0,0,1,0,0,0)),(-1,(1,0,-1,0,0,0)),(-1,(1,0,0,0,0,-1)),(-178,(1,0,0,0,0,0)),(-1,(1,0,0,0,0,1)),(-7,(1,0,0,1,0,0)),(-1,(1,0,1,0,0,0))]
def typedRowShape32_548 : LPoly := (typedRowShape32_546++typedRowShape32_547)
def typedRowShape32_549 : LPoly := [(-5,(-1,0,-1,0,1,0)),(-1,(-1,0,-1,1,1,0)),(-6,(-1,0,0,0,1,-1)),(-206,(-1,0,0,0,1,0)),(-6,(-1,0,0,0,1,1)),(-16,(-1,0,0,1,1,0)),(-1,(-1,0,0,1,1,1)),(-5,(-1,0,1,0,1,0)),(-52,(0,0,-1,0,0,0)),(-6,(0,0,-1,0,0,1)),(1,(0,0,-1,0,1,0)),(-4,(0,0,-1,1,0,0)),(1,(0,0,-1,1,0,1)),(-1,(0,0,-1,1,1,0)),(-4,(0,0,0,-1,0,-1)),(-30,(0,0,0,-1,0,0)),(-52,(0,0,0,0,0,-1)),(-926,(0,0,0,0,0,0)),(-52,(0,0,0,0,0,1)),(1,(0,0,0,0,1,-1))]
def typedRowShape32_550 : LPoly := [(61,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(-30,(0,0,0,1,0,0)),(-4,(0,0,0,1,0,1)),(-16,(0,0,0,1,1,0)),(-1,(0,0,0,1,1,1)),(1,(0,0,1,-1,0,-1)),(-4,(0,0,1,-1,0,0)),(-6,(0,0,1,0,0,-1)),(-52,(0,0,1,0,0,0)),(1,(0,0,1,0,1,0)),(-6,(1,0,-1,0,0,0)),(-1,(1,0,-1,1,0,0)),(-5,(1,0,0,0,0,-1)),(-206,(1,0,0,0,0,0)),(-5,(1,0,0,0,0,1)),(-16,(1,0,0,1,0,0)),(-1,(1,0,0,1,0,1)),(-6,(1,0,1,0,0,0))]
def typedRowShape32_551 : LPoly := (typedRowShape32_549++typedRowShape32_550)
def typedRowShape32_552 : LPoly := [(-7,(-1,0,-1,0,1,0)),(-1,(-1,0,-1,0,1,1)),(-3,(-1,0,-1,1,1,0)),(1,(-1,0,-1,1,1,1)),(-10,(-1,0,0,0,1,-1)),(-99,(-1,0,0,0,1,0)),(-10,(-1,0,0,0,1,1)),(-14,(-1,0,0,1,1,0)),(-3,(-1,0,0,1,1,1)),(-1,(-1,0,1,0,1,-1)),(-7,(-1,0,1,0,1,0)),(-31,(0,0,-1,0,0,0)),(-10,(0,0,-1,0,0,1)),(3,(0,0,-1,0,1,0)),(-5,(0,0,-1,1,0,0)),(2,(0,0,-1,1,0,1)),(-3,(0,0,-1,1,1,0)),(1,(0,0,-1,1,1,1)),(-5,(0,0,0,-1,0,-1)),(-18,(0,0,0,-1,0,0))]
def typedRowShape32_553 : LPoly := [(-31,(0,0,0,0,0,-1)),(-272,(0,0,0,0,0,0)),(-31,(0,0,0,0,0,1)),(3,(0,0,0,0,1,-1)),(31,(0,0,0,0,1,0)),(3,(0,0,0,0,1,1)),(-18,(0,0,0,1,0,0)),(-5,(0,0,0,1,0,1)),(-14,(0,0,0,1,1,0)),(-3,(0,0,0,1,1,1)),(2,(0,0,1,-1,0,-1)),(-5,(0,0,1,-1,0,0)),(-10,(0,0,1,0,0,-1)),(-31,(0,0,1,0,0,0)),(3,(0,0,1,0,1,0)),(-10,(1,0,-1,0,0,0)),(-1,(1,0,-1,0,0,1)),(-3,(1,0,-1,1,0,0)),(1,(1,0,-1,1,0,1)),(-7,(1,0,0,0,0,-1))]
def typedRowShape32_554 : LPoly := [(-99,(1,0,0,0,0,0)),(-7,(1,0,0,0,0,1)),(-14,(1,0,0,1,0,0)),(-3,(1,0,0,1,0,1)),(-1,(1,0,1,0,0,-1)),(-10,(1,0,1,0,0,0))]
def typedRowShape32_555 : LPoly := (typedRowShape32_552++(typedRowShape32_553++typedRowShape32_554))
def typedRowShape32_556 : LPoly := [(-2,(-1,0,-1,0,1,0)),(-2,(-1,0,-1,0,1,1)),(-2,(-1,0,-1,1,1,0)),(1,(-1,0,-1,1,1,1)),(-4,(-1,0,0,0,1,-1)),(-13,(-1,0,0,0,1,0)),(-4,(-1,0,0,0,1,1)),(-4,(-1,0,0,1,1,0)),(-2,(-1,0,0,1,1,1)),(-2,(-1,0,1,0,1,-1)),(-2,(-1,0,1,0,1,0)),(-6,(0,0,-1,0,0,0)),(-4,(0,0,-1,0,0,1)),(1,(0,0,-1,0,1,0)),(1,(0,0,-1,0,1,1)),(-2,(0,0,-1,1,0,0)),(1,(0,0,-1,1,0,1)),(-2,(0,0,-1,1,1,0)),(1,(0,0,-1,1,1,1)),(-2,(0,0,0,-1,0,-1))]
def typedRowShape32_557 : LPoly := [(-4,(0,0,0,-1,0,0)),(-6,(0,0,0,0,0,-1)),(-26,(0,0,0,0,0,0)),(-6,(0,0,0,0,0,1)),(1,(0,0,0,0,1,-1)),(3,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(-4,(0,0,0,1,0,0)),(-2,(0,0,0,1,0,1)),(-4,(0,0,0,1,1,0)),(-2,(0,0,0,1,1,1)),(1,(0,0,1,-1,0,-1)),(-2,(0,0,1,-1,0,0)),(-4,(0,0,1,0,0,-1)),(-6,(0,0,1,0,0,0)),(1,(0,0,1,0,1,-1)),(1,(0,0,1,0,1,0)),(-4,(1,0,-1,0,0,0)),(-2,(1,0,-1,0,0,1)),(-2,(1,0,-1,1,0,0))]
def typedRowShape32_558 : LPoly := [(1,(1,0,-1,1,0,1)),(-2,(1,0,0,0,0,-1)),(-13,(1,0,0,0,0,0)),(-2,(1,0,0,0,0,1)),(-4,(1,0,0,1,0,0)),(-2,(1,0,0,1,0,1)),(-2,(1,0,1,0,0,-1)),(-4,(1,0,1,0,0,0))]
def typedRowShape32_559 : LPoly := (typedRowShape32_556++(typedRowShape32_557++typedRowShape32_558))
def SixDet32S2_1_2_4_5_6_7_8_9_10Val : UPoly := [(1,typedRowShape32_541),(2,typedRowShape32_542),(3,typedRowShape32_543),(4,typedRowShape32_544),(5,typedRowShape32_545),(6,typedRowShape32_548),(7,typedRowShape32_551),(8,typedRowShape32_555),(9,typedRowShape32_559)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S2_1_2_4_5_6_7_8_9_10 : detFuel 9 SixDet32M [1, 2, 4, 5, 6, 7, 8, 9, 10] 2 = SixDet32S2_1_2_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet32M [2, 4, 5, 6, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.diag 2) (detFuel 8 SixDet32M [1, 4, 5, 6, 7, 8, 9, 10] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet32M [1, 2, 5, 6, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet32M [1, 2, 4, 5, 6, 8, 9, 10] 3))) ([])))) = SixDet32S2_1_2_4_5_6_7_8_9_10Val
  rw [SixDet32S3_2_4_5_6_7_8_9_10, SixDet32S3_1_4_5_6_7_8_9_10, SixDet32S3_1_2_5_6_7_8_9_10, SixDet32S3_1_2_4_5_6_8_9_10]
  all_goals decide +kernel

def typedRowShape32_560 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRowShape32_561 : LPoly := [(-1,(-1,0,0,0,0,0)),(21,(0,0,0,0,0,0))]
def typedRowShape32_562 : LPoly := [(-16,(-1,0,0,0,0,0)),(179,(0,0,0,0,0,0))]
def typedRowShape32_563 : LPoly := [(-1,(-1,0,0,-1,0,0)),(-100,(-1,0,0,0,0,0)),(1,(-1,0,0,0,1,0)),(1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,0)),(-1,(0,0,0,0,-1,0)),(1,(0,0,0,0,0,-1)),(800,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(1,(0,0,0,1,0,0)),(1,(0,0,1,0,0,0)),(1,(1,0,0,0,-1,0))]
def typedRowShape32_564 : LPoly := [(-1,(-1,0,-1,0,0,0)),(-9,(-1,0,0,-1,0,0)),(-1,(-1,0,0,0,0,-1)),(-312,(-1,0,0,0,0,0)),(-1,(-1,0,0,0,0,1)),(12,(-1,0,0,0,1,0)),(-1,(-1,0,1,0,0,0)),(12,(0,0,-1,0,0,0)),(1,(0,0,0,-1,-1,0)),(10,(0,0,0,-1,0,0)),(-11,(0,0,0,0,-1,0)),(12,(0,0,0,0,0,-1)),(2019,(0,0,0,0,0,0)),(12,(0,0,0,0,0,1)),(10,(0,0,0,1,0,0)),(12,(0,0,1,0,0,0)),(12,(1,0,0,0,-1,0))]
def typedRowShape32_565 : LPoly := [(-8,(-1,0,-1,0,0,0)),(-1,(-1,0,0,-1,0,-1)),(-29,(-1,0,0,-1,0,0)),(-7,(-1,0,0,0,0,-1)),(-512,(-1,0,0,0,0,0)),(-7,(-1,0,0,0,0,1)),(50,(-1,0,0,0,1,0)),(1,(-1,0,0,1,1,0)),(-1,(-1,0,1,-1,0,0)),(-8,(-1,0,1,0,0,0)),(51,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(1,(0,0,-1,1,0,0)),(6,(0,0,0,-1,-1,0)),(1,(0,0,0,-1,0,-1)),(36,(0,0,0,-1,0,0)),(-41,(0,0,0,0,-1,0)),(52,(0,0,0,0,0,-1)),(2882,(0,0,0,0,0,0)),(52,(0,0,0,0,0,1))]
def typedRowShape32_566 : LPoly := [(36,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(1,(0,0,1,-1,0,0)),(1,(0,0,1,0,0,-1)),(51,(0,0,1,0,0,0)),(1,(1,0,0,-1,-1,0)),(50,(1,0,0,0,-1,0))]
def typedRowShape32_567 : LPoly := (typedRowShape32_565++typedRowShape32_566)
def typedRowShape32_568 : LPoly := [(-21,(-1,0,-1,0,0,0)),(-1,(-1,0,-1,0,0,1)),(1,(-1,0,-1,0,1,0)),(-5,(-1,0,0,-1,0,-1)),(-40,(-1,0,0,-1,0,0)),(-16,(-1,0,0,0,0,-1)),(-424,(-1,0,0,0,0,0)),(-16,(-1,0,0,0,0,1)),(1,(-1,0,0,0,1,-1)),(87,(-1,0,0,0,1,0)),(1,(-1,0,0,0,1,1)),(6,(-1,0,0,1,1,0)),(1,(-1,0,1,-1,0,-1)),(-5,(-1,0,1,-1,0,0)),(-1,(-1,0,1,0,0,-1)),(-21,(-1,0,1,0,0,0)),(1,(-1,0,1,0,1,0)),(-1,(0,0,-1,0,-1,0)),(93,(0,0,-1,0,0,0)),(8,(0,0,-1,0,0,1))]
def typedRowShape32_569 : LPoly := [(6,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,0,1)),(1,(0,0,0,-1,-1,-1)),(10,(0,0,0,-1,-1,0)),(6,(0,0,0,-1,0,-1)),(56,(0,0,0,-1,0,0)),(-1,(0,0,0,0,-1,-1)),(-61,(0,0,0,0,-1,0)),(-1,(0,0,0,0,-1,1)),(99,(0,0,0,0,0,-1)),(2202,(0,0,0,0,0,0)),(99,(0,0,0,0,0,1)),(56,(0,0,0,1,0,0)),(6,(0,0,0,1,0,1)),(1,(0,0,1,-1,-1,0)),(-1,(0,0,1,-1,0,-1)),(6,(0,0,1,-1,0,0)),(-1,(0,0,1,0,-1,0)),(8,(0,0,1,0,0,-1)),(93,(0,0,1,0,0,0))]
def typedRowShape32_570 : LPoly := [(1,(1,0,-1,0,-1,0)),(6,(1,0,0,-1,-1,0)),(1,(1,0,0,0,-1,-1)),(87,(1,0,0,0,-1,0)),(1,(1,0,0,0,-1,1)),(1,(1,0,1,0,-1,0))]
def typedRowShape32_571 : LPoly := (typedRowShape32_568++(typedRowShape32_569++typedRowShape32_570))
def typedRowShape32_572 : LPoly := [(-20,(-1,0,-1,0,0,0)),(-4,(-1,0,-1,0,0,1)),(3,(-1,0,-1,0,1,0)),(1,(-1,0,-1,1,1,0)),(-7,(-1,0,0,-1,0,-1)),(-22,(-1,0,0,-1,0,0)),(-13,(-1,0,0,0,0,-1)),(-153,(-1,0,0,0,0,0)),(-13,(-1,0,0,0,0,1)),(4,(-1,0,0,0,1,-1)),(58,(-1,0,0,0,1,0)),(4,(-1,0,0,0,1,1)),(10,(-1,0,0,1,1,0)),(1,(-1,0,0,1,1,1)),(3,(-1,0,1,-1,0,-1)),(-7,(-1,0,1,-1,0,0)),(-4,(-1,0,1,0,0,-1)),(-20,(-1,0,1,0,0,0)),(3,(-1,0,1,0,1,0)),(-3,(0,0,-1,0,-1,0))]
def typedRowShape32_573 : LPoly := [(69,(0,0,-1,0,0,0)),(18,(0,0,-1,0,0,1)),(10,(0,0,-1,1,0,0)),(-4,(0,0,-1,1,0,1)),(2,(0,0,0,-1,-1,-1)),(4,(0,0,0,-1,-1,0)),(10,(0,0,0,-1,0,-1)),(36,(0,0,0,-1,0,0)),(-3,(0,0,0,0,-1,-1)),(-31,(0,0,0,0,-1,0)),(-3,(0,0,0,0,-1,1)),(79,(0,0,0,0,0,-1)),(788,(0,0,0,0,0,0)),(79,(0,0,0,0,0,1)),(36,(0,0,0,1,0,0)),(10,(0,0,0,1,0,1)),(-1,(0,0,1,-1,-1,-1)),(2,(0,0,1,-1,-1,0)),(-4,(0,0,1,-1,0,-1)),(10,(0,0,1,-1,0,0))]
def typedRowShape32_574 : LPoly := [(-3,(0,0,1,0,-1,0)),(18,(0,0,1,0,0,-1)),(69,(0,0,1,0,0,0)),(3,(1,0,-1,0,-1,0)),(1,(1,0,0,-1,-1,-1)),(10,(1,0,0,-1,-1,0)),(4,(1,0,0,0,-1,-1)),(58,(1,0,0,0,-1,0)),(4,(1,0,0,0,-1,1)),(1,(1,0,1,-1,-1,0)),(3,(1,0,1,0,-1,0))]
def typedRowShape32_575 : LPoly := (typedRowShape32_572++(typedRowShape32_573++typedRowShape32_574))
def typedRowShape32_576 : LPoly := [(-5,(-1,0,-1,0,0,0)),(-3,(-1,0,-1,0,0,1)),(1,(-1,0,-1,0,1,0)),(1,(-1,0,-1,0,1,1)),(2,(-1,0,-1,1,1,0)),(-1,(-1,0,-1,1,1,1)),(-2,(-1,0,0,-1,0,-1)),(-4,(-1,0,0,-1,0,0)),(-3,(-1,0,0,0,0,-1)),(-16,(-1,0,0,0,0,0)),(-3,(-1,0,0,0,0,1)),(3,(-1,0,0,0,1,-1)),(10,(-1,0,0,0,1,0)),(3,(-1,0,0,0,1,1)),(4,(-1,0,0,1,1,0)),(2,(-1,0,0,1,1,1)),(1,(-1,0,1,-1,0,-1)),(-2,(-1,0,1,-1,0,0)),(-3,(-1,0,1,0,0,-1)),(-5,(-1,0,1,0,0,0))]
def typedRowShape32_577 : LPoly := [(1,(-1,0,1,0,1,-1)),(1,(-1,0,1,0,1,0)),(-1,(0,0,-1,0,-1,0)),(-1,(0,0,-1,0,-1,1)),(16,(0,0,-1,0,0,0)),(10,(0,0,-1,0,0,1)),(4,(0,0,-1,1,0,0)),(-2,(0,0,-1,1,0,1)),(4,(0,0,0,-1,0,-1)),(8,(0,0,0,-1,0,0)),(-1,(0,0,0,0,-1,-1)),(-3,(0,0,0,0,-1,0)),(-1,(0,0,0,0,-1,1)),(20,(0,0,0,0,0,-1)),(94,(0,0,0,0,0,0)),(20,(0,0,0,0,0,1)),(8,(0,0,0,1,0,0)),(4,(0,0,0,1,0,1)),(-2,(0,0,1,-1,0,-1)),(4,(0,0,1,-1,0,0))]
def typedRowShape32_578 : LPoly := [(-1,(0,0,1,0,-1,-1)),(-1,(0,0,1,0,-1,0)),(10,(0,0,1,0,0,-1)),(16,(0,0,1,0,0,0)),(1,(1,0,-1,0,-1,0)),(1,(1,0,-1,0,-1,1)),(2,(1,0,0,-1,-1,-1)),(4,(1,0,0,-1,-1,0)),(3,(1,0,0,0,-1,-1)),(10,(1,0,0,0,-1,0)),(3,(1,0,0,0,-1,1)),(-1,(1,0,1,-1,-1,-1)),(2,(1,0,1,-1,-1,0)),(1,(1,0,1,0,-1,-1)),(1,(1,0,1,0,-1,0))]
def typedRowShape32_579 : LPoly := (typedRowShape32_576++(typedRowShape32_577++typedRowShape32_578))
def SixDet32S2_1_3_4_5_6_7_8_9_10Val : UPoly := [(1,typedRowShape32_560),(2,typedRowShape32_561),(3,typedRowShape32_562),(4,typedRowShape32_563),(5,typedRowShape32_564),(6,typedRowShape32_567),(7,typedRowShape32_571),(8,typedRowShape32_575),(9,typedRowShape32_579)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S2_1_3_4_5_6_7_8_9_10 : detFuel 9 SixDet32M [1, 3, 4, 5, 6, 7, 8, 9, 10] 2 = SixDet32S2_1_3_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet32M [3, 4, 5, 6, 7, 8, 9, 10] 3)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet32M [1, 3, 5, 6, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet32M [1, 3, 4, 5, 6, 8, 9, 10] 3))) ([]))) = SixDet32S2_1_3_4_5_6_7_8_9_10Val
  rw [SixDet32S3_3_4_5_6_7_8_9_10, SixDet32S3_1_3_5_6_7_8_9_10, SixDet32S3_1_3_4_5_6_8_9_10]
  all_goals decide +kernel

def typedRowShape32_580 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRowShape32_581 : LPoly := [(23,(0,0,0,0,0,0))]
def typedRowShape32_582 : LPoly := [(219,(0,0,0,0,0,0))]
def typedRowShape32_583 : LPoly := [(1,(-1,0,0,0,1,0)),(1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,-1)),(1124,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(1,(0,0,0,1,0,0)),(1,(0,0,1,0,0,0)),(1,(1,0,0,0,-1,0))]
def typedRowShape32_584 : LPoly := [(14,(-1,0,0,0,1,0)),(14,(0,0,-1,0,0,0)),(11,(0,0,0,-1,0,0)),(14,(0,0,0,0,0,-1)),(3391,(0,0,0,0,0,0)),(14,(0,0,0,0,0,1)),(11,(0,0,0,1,0,0)),(14,(0,0,1,0,0,0)),(14,(1,0,0,0,-1,0))]
def typedRowShape32_585 : LPoly := [(73,(-1,0,0,0,1,0)),(1,(-1,0,0,1,1,0)),(74,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(1,(0,0,-1,1,0,0)),(1,(0,0,0,-1,0,-1)),(46,(0,0,0,-1,0,0)),(74,(0,0,0,0,0,-1)),(6150,(0,0,0,0,0,0)),(74,(0,0,0,0,0,1)),(46,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(1,(0,0,1,-1,0,0)),(1,(0,0,1,0,0,-1)),(74,(0,0,1,0,0,0)),(1,(1,0,0,-1,-1,0)),(73,(1,0,0,0,-1,0))]
def typedRowShape32_586 : LPoly := [(1,(-1,0,-1,0,1,0)),(1,(-1,0,0,0,1,-1)),(178,(-1,0,0,0,1,0)),(1,(-1,0,0,0,1,1)),(7,(-1,0,0,1,1,0)),(1,(-1,0,1,0,1,0)),(186,(0,0,-1,0,0,0)),(10,(0,0,-1,0,0,1)),(7,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,0,1)),(7,(0,0,0,-1,0,-1)),(92,(0,0,0,-1,0,0)),(186,(0,0,0,0,0,-1)),(6583,(0,0,0,0,0,0)),(186,(0,0,0,0,0,1)),(92,(0,0,0,1,0,0)),(7,(0,0,0,1,0,1)),(-1,(0,0,1,-1,0,-1)),(7,(0,0,1,-1,0,0)),(10,(0,0,1,0,0,-1))]
def typedRowShape32_587 : LPoly := [(186,(0,0,1,0,0,0)),(1,(1,0,-1,0,-1,0)),(7,(1,0,0,-1,-1,0)),(1,(1,0,0,0,-1,-1)),(178,(1,0,0,0,-1,0)),(1,(1,0,0,0,-1,1)),(1,(1,0,1,0,-1,0))]
def typedRowShape32_588 : LPoly := (typedRowShape32_586++typedRowShape32_587)
def typedRowShape32_589 : LPoly := [(5,(-1,0,-1,0,1,0)),(1,(-1,0,-1,1,1,0)),(6,(-1,0,0,0,1,-1)),(206,(-1,0,0,0,1,0)),(6,(-1,0,0,0,1,1)),(16,(-1,0,0,1,1,0)),(1,(-1,0,0,1,1,1)),(5,(-1,0,1,0,1,0)),(228,(0,0,-1,0,0,0)),(33,(0,0,-1,0,0,1)),(16,(0,0,-1,1,0,0)),(-5,(0,0,-1,1,0,1)),(16,(0,0,0,-1,0,-1)),(92,(0,0,0,-1,0,0)),(229,(0,0,0,0,0,-1)),(3915,(0,0,0,0,0,0)),(229,(0,0,0,0,0,1)),(92,(0,0,0,1,0,0)),(16,(0,0,0,1,0,1)),(-5,(0,0,1,-1,0,-1))]
def typedRowShape32_590 : LPoly := [(16,(0,0,1,-1,0,0)),(33,(0,0,1,0,0,-1)),(228,(0,0,1,0,0,0)),(5,(1,0,-1,0,-1,0)),(1,(1,0,0,-1,-1,-1)),(16,(1,0,0,-1,-1,0)),(6,(1,0,0,0,-1,-1)),(206,(1,0,0,0,-1,0)),(6,(1,0,0,0,-1,1)),(1,(1,0,1,-1,-1,0)),(5,(1,0,1,0,-1,0))]
def typedRowShape32_591 : LPoly := (typedRowShape32_589++typedRowShape32_590)
def typedRowShape32_592 : LPoly := [(7,(-1,0,-1,0,1,0)),(1,(-1,0,-1,0,1,1)),(3,(-1,0,-1,1,1,0)),(-1,(-1,0,-1,1,1,1)),(10,(-1,0,0,0,1,-1)),(99,(-1,0,0,0,1,0)),(10,(-1,0,0,0,1,1)),(14,(-1,0,0,1,1,0)),(3,(-1,0,0,1,1,1)),(1,(-1,0,1,0,1,-1)),(7,(-1,0,1,0,1,0)),(124,(0,0,-1,0,0,0)),(41,(0,0,-1,0,0,1)),(14,(0,0,-1,1,0,0)),(-6,(0,0,-1,1,0,1)),(14,(0,0,0,-1,0,-1)),(44,(0,0,0,-1,0,0)),(127,(0,0,0,0,0,-1)),(1138,(0,0,0,0,0,0)),(127,(0,0,0,0,0,1))]
def typedRowShape32_593 : LPoly := [(44,(0,0,0,1,0,0)),(14,(0,0,0,1,0,1)),(-6,(0,0,1,-1,0,-1)),(14,(0,0,1,-1,0,0)),(41,(0,0,1,0,0,-1)),(124,(0,0,1,0,0,0)),(7,(1,0,-1,0,-1,0)),(1,(1,0,-1,0,-1,1)),(3,(1,0,0,-1,-1,-1)),(14,(1,0,0,-1,-1,0)),(10,(1,0,0,0,-1,-1)),(99,(1,0,0,0,-1,0)),(10,(1,0,0,0,-1,1)),(-1,(1,0,1,-1,-1,-1)),(3,(1,0,1,-1,-1,0)),(1,(1,0,1,0,-1,-1)),(7,(1,0,1,0,-1,0))]
def typedRowShape32_594 : LPoly := (typedRowShape32_592++typedRowShape32_593)
def typedRowShape32_595 : LPoly := [(2,(-1,0,-1,0,1,0)),(2,(-1,0,-1,0,1,1)),(2,(-1,0,-1,1,1,0)),(-1,(-1,0,-1,1,1,1)),(4,(-1,0,0,0,1,-1)),(13,(-1,0,0,0,1,0)),(4,(-1,0,0,0,1,1)),(4,(-1,0,0,1,1,0)),(2,(-1,0,0,1,1,1)),(2,(-1,0,1,0,1,-1)),(2,(-1,0,1,0,1,0)),(23,(0,0,-1,0,0,0)),(15,(0,0,-1,0,0,1)),(4,(0,0,-1,1,0,0)),(-2,(0,0,-1,1,0,1)),(4,(0,0,0,-1,0,-1)),(8,(0,0,0,-1,0,0)),(25,(0,0,0,0,0,-1)),(116,(0,0,0,0,0,0)),(25,(0,0,0,0,0,1))]
def typedRowShape32_596 : LPoly := [(8,(0,0,0,1,0,0)),(4,(0,0,0,1,0,1)),(-2,(0,0,1,-1,0,-1)),(4,(0,0,1,-1,0,0)),(15,(0,0,1,0,0,-1)),(23,(0,0,1,0,0,0)),(2,(1,0,-1,0,-1,0)),(2,(1,0,-1,0,-1,1)),(2,(1,0,0,-1,-1,-1)),(4,(1,0,0,-1,-1,0)),(4,(1,0,0,0,-1,-1)),(13,(1,0,0,0,-1,0)),(4,(1,0,0,0,-1,1)),(-1,(1,0,1,-1,-1,-1)),(2,(1,0,1,-1,-1,0)),(2,(1,0,1,0,-1,-1)),(2,(1,0,1,0,-1,0))]
def typedRowShape32_597 : LPoly := (typedRowShape32_595++typedRowShape32_596)
def SixDet32S2_2_3_4_5_6_7_8_9_10Val : UPoly := [(0,typedRowShape32_580),(1,typedRowShape32_581),(2,typedRowShape32_582),(3,typedRowShape32_583),(4,typedRowShape32_584),(5,typedRowShape32_585),(6,typedRowShape32_588),(7,typedRowShape32_591),(8,typedRowShape32_594),(9,typedRowShape32_597)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S2_2_3_4_5_6_7_8_9_10 : detFuel 9 SixDet32M [2, 3, 4, 5, 6, 7, 8, 9, 10] 2 = SixDet32S2_2_3_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.diag 2) (detFuel 8 SixDet32M [3, 4, 5, 6, 7, 8, 9, 10] 3)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet32M [2, 3, 5, 6, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet32M [2, 3, 4, 5, 6, 8, 9, 10] 3))) ([]))) = SixDet32S2_2_3_4_5_6_7_8_9_10Val
  rw [SixDet32S3_3_4_5_6_7_8_9_10, SixDet32S3_2_3_5_6_7_8_9_10, SixDet32S3_2_3_4_5_6_8_9_10]
  all_goals decide +kernel

def typedRowShape32_598 : LPoly := [(1,(0,-1,0,0,0,0))]
def typedRowShape32_599 : LPoly := [(23,(0,-1,0,0,0,0)),(-1,(0,0,0,0,0,0))]
def typedRowShape32_600 : LPoly := [(219,(0,-1,0,0,0,0)),(-19,(0,0,0,0,0,0))]
def typedRowShape32_601 : LPoly := [(1,(-1,-1,0,0,0,0)),(-1,(-1,0,0,0,1,0)),(1,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,0,0)),(1,(0,-1,0,0,0,-1)),(1124,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(1,(0,-1,0,1,0,0)),(1,(0,-1,1,0,0,0)),(-144,(0,0,0,0,0,0)),(1,(1,-1,0,0,0,0)),(-1,(1,0,0,0,0,0))]
def typedRowShape32_602 : LPoly := [(14,(-1,-1,0,0,0,0)),(-14,(-1,0,0,0,1,0)),(14,(0,-1,-1,0,0,0)),(11,(0,-1,0,-1,0,0)),(14,(0,-1,0,0,0,-1)),(3391,(0,-1,0,0,0,0)),(14,(0,-1,0,0,0,1)),(11,(0,-1,0,1,0,0)),(14,(0,-1,1,0,0,0)),(-1,(0,0,-1,0,0,0)),(-1,(0,0,0,-1,0,0)),(-1,(0,0,0,0,0,-1)),(-562,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(1,(0,0,0,0,1,0)),(-1,(0,0,0,1,0,0)),(-1,(0,0,1,0,0,0)),(14,(1,-1,0,0,0,0)),(-14,(1,0,0,0,0,0))]
def typedRowShape32_603 : LPoly := [(1,(-1,-1,0,-1,0,0)),(73,(-1,-1,0,0,0,0)),(-73,(-1,0,0,0,1,0)),(-1,(-1,0,0,1,1,0)),(74,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1)),(1,(0,-1,-1,1,0,0)),(1,(0,-1,0,-1,0,-1)),(46,(0,-1,0,-1,0,0)),(74,(0,-1,0,0,0,-1)),(6150,(0,-1,0,0,0,0)),(74,(0,-1,0,0,0,1)),(46,(0,-1,0,1,0,0)),(1,(0,-1,0,1,0,1)),(1,(0,-1,1,-1,0,0)),(1,(0,-1,1,0,0,-1)),(74,(0,-1,1,0,0,0)),(-10,(0,0,-1,0,0,0)),(-8,(0,0,0,-1,0,0)),(-10,(0,0,0,0,0,-1))]
def typedRowShape32_604 : LPoly := [(-1216,(0,0,0,0,0,0)),(-10,(0,0,0,0,0,1)),(11,(0,0,0,0,1,0)),(-8,(0,0,0,1,0,0)),(-1,(0,0,0,1,1,0)),(-10,(0,0,1,0,0,0)),(73,(1,-1,0,0,0,0)),(1,(1,-1,0,1,0,0)),(-73,(1,0,0,0,0,0)),(-1,(1,0,0,1,0,0))]
def typedRowShape32_605 : LPoly := (typedRowShape32_603++typedRowShape32_604)
def typedRowShape32_606 : LPoly := [(1,(-1,-1,-1,0,0,0)),(7,(-1,-1,0,-1,0,0)),(1,(-1,-1,0,0,0,-1)),(178,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,0,1)),(1,(-1,-1,1,0,0,0)),(-1,(-1,0,-1,0,1,0)),(-1,(-1,0,0,0,1,-1)),(-178,(-1,0,0,0,1,0)),(-1,(-1,0,0,0,1,1)),(-7,(-1,0,0,1,1,0)),(-1,(-1,0,1,0,1,0)),(186,(0,-1,-1,0,0,0)),(10,(0,-1,-1,0,0,1)),(7,(0,-1,-1,1,0,0)),(-1,(0,-1,-1,1,0,1)),(7,(0,-1,0,-1,0,-1)),(92,(0,-1,0,-1,0,0)),(186,(0,-1,0,0,0,-1)),(6583,(0,-1,0,0,0,0))]
def typedRowShape32_607 : LPoly := [(186,(0,-1,0,0,0,1)),(92,(0,-1,0,1,0,0)),(7,(0,-1,0,1,0,1)),(-1,(0,-1,1,-1,0,-1)),(7,(0,-1,1,-1,0,0)),(10,(0,-1,1,0,0,-1)),(186,(0,-1,1,0,0,0)),(-35,(0,0,-1,0,0,0)),(-1,(0,0,-1,0,0,1)),(-1,(0,0,-1,1,0,0)),(-1,(0,0,0,-1,0,-1)),(-23,(0,0,0,-1,0,0)),(-35,(0,0,0,0,0,-1)),(-1462,(0,0,0,0,0,0)),(-35,(0,0,0,0,0,1)),(41,(0,0,0,0,1,0)),(-23,(0,0,0,1,0,0)),(-1,(0,0,0,1,0,1)),(-7,(0,0,0,1,1,0)),(-1,(0,0,1,-1,0,0))]
def typedRowShape32_608 : LPoly := [(-1,(0,0,1,0,0,-1)),(-35,(0,0,1,0,0,0)),(1,(1,-1,-1,0,0,0)),(1,(1,-1,0,0,0,-1)),(178,(1,-1,0,0,0,0)),(1,(1,-1,0,0,0,1)),(7,(1,-1,0,1,0,0)),(1,(1,-1,1,0,0,0)),(-1,(1,0,-1,0,0,0)),(-1,(1,0,0,0,0,-1)),(-178,(1,0,0,0,0,0)),(-1,(1,0,0,0,0,1)),(-7,(1,0,0,1,0,0)),(-1,(1,0,1,0,0,0))]
def typedRowShape32_609 : LPoly := (typedRowShape32_606++(typedRowShape32_607++typedRowShape32_608))
def typedRowShape32_610 : LPoly := [(6,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,-1,0,-1)),(16,(-1,-1,0,-1,0,0)),(5,(-1,-1,0,0,0,-1)),(206,(-1,-1,0,0,0,0)),(5,(-1,-1,0,0,0,1)),(1,(-1,-1,1,-1,0,0)),(6,(-1,-1,1,0,0,0)),(-5,(-1,0,-1,0,1,0)),(-1,(-1,0,-1,1,1,0)),(-6,(-1,0,0,0,1,-1)),(-206,(-1,0,0,0,1,0)),(-6,(-1,0,0,0,1,1)),(-16,(-1,0,0,1,1,0)),(-1,(-1,0,0,1,1,1)),(-5,(-1,0,1,0,1,0)),(229,(0,-1,-1,0,0,0)),(33,(0,-1,-1,0,0,1)),(16,(0,-1,-1,1,0,0)),(-5,(0,-1,-1,1,0,1))]
def typedRowShape32_611 : LPoly := [(16,(0,-1,0,-1,0,-1)),(92,(0,-1,0,-1,0,0)),(228,(0,-1,0,0,0,-1)),(3915,(0,-1,0,0,0,0)),(228,(0,-1,0,0,0,1)),(92,(0,-1,0,1,0,0)),(16,(0,-1,0,1,0,1)),(-5,(0,-1,1,-1,0,-1)),(16,(0,-1,1,-1,0,0)),(33,(0,-1,1,0,0,-1)),(229,(0,-1,1,0,0,0)),(-52,(0,0,-1,0,0,0)),(-6,(0,0,-1,0,0,1)),(1,(0,0,-1,0,1,0)),(-4,(0,0,-1,1,0,0)),(1,(0,0,-1,1,0,1)),(-1,(0,0,-1,1,1,0)),(-4,(0,0,0,-1,0,-1)),(-30,(0,0,0,-1,0,0)),(-52,(0,0,0,0,0,-1))]
def typedRowShape32_612 : LPoly := [(-926,(0,0,0,0,0,0)),(-52,(0,0,0,0,0,1)),(1,(0,0,0,0,1,-1)),(61,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(-30,(0,0,0,1,0,0)),(-4,(0,0,0,1,0,1)),(-16,(0,0,0,1,1,0)),(-1,(0,0,0,1,1,1)),(1,(0,0,1,-1,0,-1)),(-4,(0,0,1,-1,0,0)),(-6,(0,0,1,0,0,-1)),(-52,(0,0,1,0,0,0)),(1,(0,0,1,0,1,0)),(6,(1,-1,-1,0,0,0)),(1,(1,-1,-1,1,0,0)),(5,(1,-1,0,0,0,-1)),(206,(1,-1,0,0,0,0)),(5,(1,-1,0,0,0,1)),(16,(1,-1,0,1,0,0))]
def typedRowShape32_613 : LPoly := [(1,(1,-1,0,1,0,1)),(6,(1,-1,1,0,0,0)),(-6,(1,0,-1,0,0,0)),(-1,(1,0,-1,1,0,0)),(-5,(1,0,0,0,0,-1)),(-206,(1,0,0,0,0,0)),(-5,(1,0,0,0,0,1)),(-16,(1,0,0,1,0,0)),(-1,(1,0,0,1,0,1)),(-6,(1,0,1,0,0,0))]
def typedRowShape32_614 : LPoly := ((typedRowShape32_610++typedRowShape32_611)++(typedRowShape32_612++typedRowShape32_613))
def typedRowShape32_615 : LPoly := [(10,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,0,0,1)),(3,(-1,-1,0,-1,0,-1)),(14,(-1,-1,0,-1,0,0)),(7,(-1,-1,0,0,0,-1)),(99,(-1,-1,0,0,0,0)),(7,(-1,-1,0,0,0,1)),(-1,(-1,-1,1,-1,0,-1)),(3,(-1,-1,1,-1,0,0)),(1,(-1,-1,1,0,0,-1)),(10,(-1,-1,1,0,0,0)),(-7,(-1,0,-1,0,1,0)),(-1,(-1,0,-1,0,1,1)),(-3,(-1,0,-1,1,1,0)),(1,(-1,0,-1,1,1,1)),(-10,(-1,0,0,0,1,-1)),(-99,(-1,0,0,0,1,0)),(-10,(-1,0,0,0,1,1)),(-14,(-1,0,0,1,1,0)),(-3,(-1,0,0,1,1,1))]
def typedRowShape32_616 : LPoly := [(-1,(-1,0,1,0,1,-1)),(-7,(-1,0,1,0,1,0)),(127,(0,-1,-1,0,0,0)),(41,(0,-1,-1,0,0,1)),(14,(0,-1,-1,1,0,0)),(-6,(0,-1,-1,1,0,1)),(14,(0,-1,0,-1,0,-1)),(44,(0,-1,0,-1,0,0)),(124,(0,-1,0,0,0,-1)),(1138,(0,-1,0,0,0,0)),(124,(0,-1,0,0,0,1)),(44,(0,-1,0,1,0,0)),(14,(0,-1,0,1,0,1)),(-6,(0,-1,1,-1,0,-1)),(14,(0,-1,1,-1,0,0)),(41,(0,-1,1,0,0,-1)),(127,(0,-1,1,0,0,0)),(-31,(0,0,-1,0,0,0)),(-10,(0,0,-1,0,0,1)),(3,(0,0,-1,0,1,0))]
def typedRowShape32_617 : LPoly := [(-5,(0,0,-1,1,0,0)),(2,(0,0,-1,1,0,1)),(-3,(0,0,-1,1,1,0)),(1,(0,0,-1,1,1,1)),(-5,(0,0,0,-1,0,-1)),(-18,(0,0,0,-1,0,0)),(-31,(0,0,0,0,0,-1)),(-272,(0,0,0,0,0,0)),(-31,(0,0,0,0,0,1)),(3,(0,0,0,0,1,-1)),(31,(0,0,0,0,1,0)),(3,(0,0,0,0,1,1)),(-18,(0,0,0,1,0,0)),(-5,(0,0,0,1,0,1)),(-14,(0,0,0,1,1,0)),(-3,(0,0,0,1,1,1)),(2,(0,0,1,-1,0,-1)),(-5,(0,0,1,-1,0,0)),(-10,(0,0,1,0,0,-1)),(-31,(0,0,1,0,0,0))]
def typedRowShape32_618 : LPoly := [(3,(0,0,1,0,1,0)),(10,(1,-1,-1,0,0,0)),(1,(1,-1,-1,0,0,1)),(3,(1,-1,-1,1,0,0)),(-1,(1,-1,-1,1,0,1)),(7,(1,-1,0,0,0,-1)),(99,(1,-1,0,0,0,0)),(7,(1,-1,0,0,0,1)),(14,(1,-1,0,1,0,0)),(3,(1,-1,0,1,0,1)),(1,(1,-1,1,0,0,-1)),(10,(1,-1,1,0,0,0)),(-10,(1,0,-1,0,0,0)),(-1,(1,0,-1,0,0,1)),(-3,(1,0,-1,1,0,0)),(1,(1,0,-1,1,0,1)),(-7,(1,0,0,0,0,-1)),(-99,(1,0,0,0,0,0)),(-7,(1,0,0,0,0,1)),(-14,(1,0,0,1,0,0))]
def typedRowShape32_619 : LPoly := [(-3,(1,0,0,1,0,1)),(-1,(1,0,1,0,0,-1)),(-10,(1,0,1,0,0,0))]
def typedRowShape32_620 : LPoly := ((typedRowShape32_615++typedRowShape32_616)++(typedRowShape32_617++(typedRowShape32_618++typedRowShape32_619)))
def typedRowShape32_621 : LPoly := [(4,(-1,-1,-1,0,0,0)),(2,(-1,-1,-1,0,0,1)),(2,(-1,-1,0,-1,0,-1)),(4,(-1,-1,0,-1,0,0)),(2,(-1,-1,0,0,0,-1)),(13,(-1,-1,0,0,0,0)),(2,(-1,-1,0,0,0,1)),(-1,(-1,-1,1,-1,0,-1)),(2,(-1,-1,1,-1,0,0)),(2,(-1,-1,1,0,0,-1)),(4,(-1,-1,1,0,0,0)),(-2,(-1,0,-1,0,1,0)),(-2,(-1,0,-1,0,1,1)),(-2,(-1,0,-1,1,1,0)),(1,(-1,0,-1,1,1,1)),(-4,(-1,0,0,0,1,-1)),(-13,(-1,0,0,0,1,0)),(-4,(-1,0,0,0,1,1)),(-4,(-1,0,0,1,1,0)),(-2,(-1,0,0,1,1,1))]
def typedRowShape32_622 : LPoly := [(-2,(-1,0,1,0,1,-1)),(-2,(-1,0,1,0,1,0)),(25,(0,-1,-1,0,0,0)),(15,(0,-1,-1,0,0,1)),(4,(0,-1,-1,1,0,0)),(-2,(0,-1,-1,1,0,1)),(4,(0,-1,0,-1,0,-1)),(8,(0,-1,0,-1,0,0)),(23,(0,-1,0,0,0,-1)),(116,(0,-1,0,0,0,0)),(23,(0,-1,0,0,0,1)),(8,(0,-1,0,1,0,0)),(4,(0,-1,0,1,0,1)),(-2,(0,-1,1,-1,0,-1)),(4,(0,-1,1,-1,0,0)),(15,(0,-1,1,0,0,-1)),(25,(0,-1,1,0,0,0)),(-6,(0,0,-1,0,0,0)),(-4,(0,0,-1,0,0,1)),(1,(0,0,-1,0,1,0))]
def typedRowShape32_623 : LPoly := [(1,(0,0,-1,0,1,1)),(-2,(0,0,-1,1,0,0)),(1,(0,0,-1,1,0,1)),(-2,(0,0,-1,1,1,0)),(1,(0,0,-1,1,1,1)),(-2,(0,0,0,-1,0,-1)),(-4,(0,0,0,-1,0,0)),(-6,(0,0,0,0,0,-1)),(-26,(0,0,0,0,0,0)),(-6,(0,0,0,0,0,1)),(1,(0,0,0,0,1,-1)),(3,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(-4,(0,0,0,1,0,0)),(-2,(0,0,0,1,0,1)),(-4,(0,0,0,1,1,0)),(-2,(0,0,0,1,1,1)),(1,(0,0,1,-1,0,-1)),(-2,(0,0,1,-1,0,0)),(-4,(0,0,1,0,0,-1))]
def typedRowShape32_624 : LPoly := [(-6,(0,0,1,0,0,0)),(1,(0,0,1,0,1,-1)),(1,(0,0,1,0,1,0)),(4,(1,-1,-1,0,0,0)),(2,(1,-1,-1,0,0,1)),(2,(1,-1,-1,1,0,0)),(-1,(1,-1,-1,1,0,1)),(2,(1,-1,0,0,0,-1)),(13,(1,-1,0,0,0,0)),(2,(1,-1,0,0,0,1)),(4,(1,-1,0,1,0,0)),(2,(1,-1,0,1,0,1)),(2,(1,-1,1,0,0,-1)),(4,(1,-1,1,0,0,0)),(-4,(1,0,-1,0,0,0)),(-2,(1,0,-1,0,0,1)),(-2,(1,0,-1,1,0,0)),(1,(1,0,-1,1,0,1)),(-2,(1,0,0,0,0,-1)),(-13,(1,0,0,0,0,0))]
def typedRowShape32_625 : LPoly := [(-2,(1,0,0,0,0,1)),(-4,(1,0,0,1,0,0)),(-2,(1,0,0,1,0,1)),(-2,(1,0,1,0,0,-1)),(-4,(1,0,1,0,0,0))]
def typedRowShape32_626 : LPoly := ((typedRowShape32_621++typedRowShape32_622)++(typedRowShape32_623++(typedRowShape32_624++typedRowShape32_625)))
def SixDet32S1_0_1_2_4_5_6_7_8_9_10Val : UPoly := [(1,typedRowShape32_598),(2,typedRowShape32_599),(3,typedRowShape32_600),(4,typedRowShape32_601),(5,typedRowShape32_602),(6,typedRowShape32_605),(7,typedRowShape32_609),(8,typedRowShape32_614),(9,typedRowShape32_620),(10,typedRowShape32_626)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S1_0_1_2_4_5_6_7_8_9_10 : detFuel 10 SixDet32M [0, 1, 2, 4, 5, 6, 7, 8, 9, 10] 1 = SixDet32S1_0_1_2_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 9 SixDet32M [1, 2, 4, 5, 6, 7, 8, 9, 10] 2)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 9 SixDet32M [0, 2, 4, 5, 6, 7, 8, 9, 10] 2))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 9 SixDet32M [0, 1, 4, 5, 6, 7, 8, 9, 10] 2)) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 9 SixDet32M [0, 1, 2, 5, 6, 7, 8, 9, 10] 2))) ([])))) = SixDet32S1_0_1_2_4_5_6_7_8_9_10Val
  rw [SixDet32S2_1_2_4_5_6_7_8_9_10, SixDet32S2_0_2_4_5_6_7_8_9_10, SixDet32S2_0_1_4_5_6_7_8_9_10, SixDet32S2_0_1_2_5_6_7_8_9_10]
  all_goals decide +kernel

def typedRowShape32_627 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRowShape32_628 : LPoly := [(-1,(0,-1,0,0,0,0)),(23,(0,0,0,0,0,0))]
def typedRowShape32_629 : LPoly := [(-19,(0,-1,0,0,0,0)),(219,(0,0,0,0,0,0))]
def typedRowShape32_630 : LPoly := [(-1,(-1,-1,0,0,0,0)),(1,(-1,0,0,0,1,0)),(-144,(0,-1,0,0,0,0)),(1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,-1)),(1124,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(1,(0,0,0,1,0,0)),(1,(0,0,1,0,0,0)),(-1,(1,-1,0,0,-1,0)),(1,(1,0,0,0,-1,0))]
def typedRowShape32_631 : LPoly := [(-14,(-1,-1,0,0,0,0)),(14,(-1,0,0,0,1,0)),(-1,(0,-1,-1,0,0,0)),(-1,(0,-1,0,-1,0,0)),(1,(0,-1,0,0,-1,0)),(-1,(0,-1,0,0,0,-1)),(-562,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,0,1)),(-1,(0,-1,0,1,0,0)),(-1,(0,-1,1,0,0,0)),(14,(0,0,-1,0,0,0)),(11,(0,0,0,-1,0,0)),(14,(0,0,0,0,0,-1)),(3391,(0,0,0,0,0,0)),(14,(0,0,0,0,0,1)),(11,(0,0,0,1,0,0)),(14,(0,0,1,0,0,0)),(-14,(1,-1,0,0,-1,0)),(14,(1,0,0,0,-1,0))]
def typedRowShape32_632 : LPoly := [(-1,(-1,-1,0,-1,0,0)),(-73,(-1,-1,0,0,0,0)),(73,(-1,0,0,0,1,0)),(1,(-1,0,0,1,1,0)),(-10,(0,-1,-1,0,0,0)),(-1,(0,-1,0,-1,-1,0)),(-8,(0,-1,0,-1,0,0)),(11,(0,-1,0,0,-1,0)),(-10,(0,-1,0,0,0,-1)),(-1216,(0,-1,0,0,0,0)),(-10,(0,-1,0,0,0,1)),(-8,(0,-1,0,1,0,0)),(-10,(0,-1,1,0,0,0)),(74,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(1,(0,0,-1,1,0,0)),(1,(0,0,0,-1,0,-1)),(46,(0,0,0,-1,0,0)),(74,(0,0,0,0,0,-1)),(6150,(0,0,0,0,0,0))]
def typedRowShape32_633 : LPoly := [(74,(0,0,0,0,0,1)),(46,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(1,(0,0,1,-1,0,0)),(1,(0,0,1,0,0,-1)),(74,(0,0,1,0,0,0)),(-1,(1,-1,0,-1,-1,0)),(-73,(1,-1,0,0,-1,0)),(1,(1,0,0,-1,-1,0)),(73,(1,0,0,0,-1,0))]
def typedRowShape32_634 : LPoly := (typedRowShape32_632++typedRowShape32_633)
def typedRowShape32_635 : LPoly := [(-1,(-1,-1,-1,0,0,0)),(-7,(-1,-1,0,-1,0,0)),(-1,(-1,-1,0,0,0,-1)),(-178,(-1,-1,0,0,0,0)),(-1,(-1,-1,0,0,0,1)),(-1,(-1,-1,1,0,0,0)),(1,(-1,0,-1,0,1,0)),(1,(-1,0,0,0,1,-1)),(178,(-1,0,0,0,1,0)),(1,(-1,0,0,0,1,1)),(7,(-1,0,0,1,1,0)),(1,(-1,0,1,0,1,0)),(-35,(0,-1,-1,0,0,0)),(-1,(0,-1,-1,0,0,1)),(-1,(0,-1,-1,1,0,0)),(-7,(0,-1,0,-1,-1,0)),(-1,(0,-1,0,-1,0,-1)),(-23,(0,-1,0,-1,0,0)),(41,(0,-1,0,0,-1,0)),(-35,(0,-1,0,0,0,-1))]
def typedRowShape32_636 : LPoly := [(-1462,(0,-1,0,0,0,0)),(-35,(0,-1,0,0,0,1)),(-23,(0,-1,0,1,0,0)),(-1,(0,-1,0,1,0,1)),(-1,(0,-1,1,-1,0,0)),(-1,(0,-1,1,0,0,-1)),(-35,(0,-1,1,0,0,0)),(186,(0,0,-1,0,0,0)),(10,(0,0,-1,0,0,1)),(7,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,0,1)),(7,(0,0,0,-1,0,-1)),(92,(0,0,0,-1,0,0)),(186,(0,0,0,0,0,-1)),(6583,(0,0,0,0,0,0)),(186,(0,0,0,0,0,1)),(92,(0,0,0,1,0,0)),(7,(0,0,0,1,0,1)),(-1,(0,0,1,-1,0,-1)),(7,(0,0,1,-1,0,0))]
def typedRowShape32_637 : LPoly := [(10,(0,0,1,0,0,-1)),(186,(0,0,1,0,0,0)),(-1,(1,-1,-1,0,-1,0)),(-7,(1,-1,0,-1,-1,0)),(-1,(1,-1,0,0,-1,-1)),(-178,(1,-1,0,0,-1,0)),(-1,(1,-1,0,0,-1,1)),(-1,(1,-1,1,0,-1,0)),(1,(1,0,-1,0,-1,0)),(7,(1,0,0,-1,-1,0)),(1,(1,0,0,0,-1,-1)),(178,(1,0,0,0,-1,0)),(1,(1,0,0,0,-1,1)),(1,(1,0,1,0,-1,0))]
def typedRowShape32_638 : LPoly := (typedRowShape32_635++(typedRowShape32_636++typedRowShape32_637))
def typedRowShape32_639 : LPoly := [(-6,(-1,-1,-1,0,0,0)),(-1,(-1,-1,0,-1,0,-1)),(-16,(-1,-1,0,-1,0,0)),(-5,(-1,-1,0,0,0,-1)),(-206,(-1,-1,0,0,0,0)),(-5,(-1,-1,0,0,0,1)),(-1,(-1,-1,1,-1,0,0)),(-6,(-1,-1,1,0,0,0)),(5,(-1,0,-1,0,1,0)),(1,(-1,0,-1,1,1,0)),(6,(-1,0,0,0,1,-1)),(206,(-1,0,0,0,1,0)),(6,(-1,0,0,0,1,1)),(16,(-1,0,0,1,1,0)),(1,(-1,0,0,1,1,1)),(5,(-1,0,1,0,1,0)),(1,(0,-1,-1,0,-1,0)),(-52,(0,-1,-1,0,0,0)),(-6,(0,-1,-1,0,0,1)),(-4,(0,-1,-1,1,0,0))]
def typedRowShape32_640 : LPoly := [(1,(0,-1,-1,1,0,1)),(-1,(0,-1,0,-1,-1,-1)),(-16,(0,-1,0,-1,-1,0)),(-4,(0,-1,0,-1,0,-1)),(-30,(0,-1,0,-1,0,0)),(1,(0,-1,0,0,-1,-1)),(61,(0,-1,0,0,-1,0)),(1,(0,-1,0,0,-1,1)),(-52,(0,-1,0,0,0,-1)),(-926,(0,-1,0,0,0,0)),(-52,(0,-1,0,0,0,1)),(-30,(0,-1,0,1,0,0)),(-4,(0,-1,0,1,0,1)),(-1,(0,-1,1,-1,-1,0)),(1,(0,-1,1,-1,0,-1)),(-4,(0,-1,1,-1,0,0)),(1,(0,-1,1,0,-1,0)),(-6,(0,-1,1,0,0,-1)),(-52,(0,-1,1,0,0,0)),(228,(0,0,-1,0,0,0))]
def typedRowShape32_641 : LPoly := [(33,(0,0,-1,0,0,1)),(16,(0,0,-1,1,0,0)),(-5,(0,0,-1,1,0,1)),(16,(0,0,0,-1,0,-1)),(92,(0,0,0,-1,0,0)),(229,(0,0,0,0,0,-1)),(3915,(0,0,0,0,0,0)),(229,(0,0,0,0,0,1)),(92,(0,0,0,1,0,0)),(16,(0,0,0,1,0,1)),(-5,(0,0,1,-1,0,-1)),(16,(0,0,1,-1,0,0)),(33,(0,0,1,0,0,-1)),(228,(0,0,1,0,0,0)),(-5,(1,-1,-1,0,-1,0)),(-1,(1,-1,0,-1,-1,-1)),(-16,(1,-1,0,-1,-1,0)),(-6,(1,-1,0,0,-1,-1)),(-206,(1,-1,0,0,-1,0)),(-6,(1,-1,0,0,-1,1))]
def typedRowShape32_642 : LPoly := [(-1,(1,-1,1,-1,-1,0)),(-5,(1,-1,1,0,-1,0)),(5,(1,0,-1,0,-1,0)),(1,(1,0,0,-1,-1,-1)),(16,(1,0,0,-1,-1,0)),(6,(1,0,0,0,-1,-1)),(206,(1,0,0,0,-1,0)),(6,(1,0,0,0,-1,1)),(1,(1,0,1,-1,-1,0)),(5,(1,0,1,0,-1,0))]
def typedRowShape32_643 : LPoly := ((typedRowShape32_639++typedRowShape32_640)++(typedRowShape32_641++typedRowShape32_642))
def typedRowShape32_644 : LPoly := [(-10,(-1,-1,-1,0,0,0)),(-1,(-1,-1,-1,0,0,1)),(-3,(-1,-1,0,-1,0,-1)),(-14,(-1,-1,0,-1,0,0)),(-7,(-1,-1,0,0,0,-1)),(-99,(-1,-1,0,0,0,0)),(-7,(-1,-1,0,0,0,1)),(1,(-1,-1,1,-1,0,-1)),(-3,(-1,-1,1,-1,0,0)),(-1,(-1,-1,1,0,0,-1)),(-10,(-1,-1,1,0,0,0)),(7,(-1,0,-1,0,1,0)),(1,(-1,0,-1,0,1,1)),(3,(-1,0,-1,1,1,0)),(-1,(-1,0,-1,1,1,1)),(10,(-1,0,0,0,1,-1)),(99,(-1,0,0,0,1,0)),(10,(-1,0,0,0,1,1)),(14,(-1,0,0,1,1,0)),(3,(-1,0,0,1,1,1))]
def typedRowShape32_645 : LPoly := [(1,(-1,0,1,0,1,-1)),(7,(-1,0,1,0,1,0)),(3,(0,-1,-1,0,-1,0)),(-31,(0,-1,-1,0,0,0)),(-10,(0,-1,-1,0,0,1)),(-5,(0,-1,-1,1,0,0)),(2,(0,-1,-1,1,0,1)),(-3,(0,-1,0,-1,-1,-1)),(-14,(0,-1,0,-1,-1,0)),(-5,(0,-1,0,-1,0,-1)),(-18,(0,-1,0,-1,0,0)),(3,(0,-1,0,0,-1,-1)),(31,(0,-1,0,0,-1,0)),(3,(0,-1,0,0,-1,1)),(-31,(0,-1,0,0,0,-1)),(-272,(0,-1,0,0,0,0)),(-31,(0,-1,0,0,0,1)),(-18,(0,-1,0,1,0,0)),(-5,(0,-1,0,1,0,1)),(1,(0,-1,1,-1,-1,-1))]
def typedRowShape32_646 : LPoly := [(-3,(0,-1,1,-1,-1,0)),(2,(0,-1,1,-1,0,-1)),(-5,(0,-1,1,-1,0,0)),(3,(0,-1,1,0,-1,0)),(-10,(0,-1,1,0,0,-1)),(-31,(0,-1,1,0,0,0)),(124,(0,0,-1,0,0,0)),(41,(0,0,-1,0,0,1)),(14,(0,0,-1,1,0,0)),(-6,(0,0,-1,1,0,1)),(14,(0,0,0,-1,0,-1)),(44,(0,0,0,-1,0,0)),(127,(0,0,0,0,0,-1)),(1138,(0,0,0,0,0,0)),(127,(0,0,0,0,0,1)),(44,(0,0,0,1,0,0)),(14,(0,0,0,1,0,1)),(-6,(0,0,1,-1,0,-1)),(14,(0,0,1,-1,0,0)),(41,(0,0,1,0,0,-1))]
def typedRowShape32_647 : LPoly := [(124,(0,0,1,0,0,0)),(-7,(1,-1,-1,0,-1,0)),(-1,(1,-1,-1,0,-1,1)),(-3,(1,-1,0,-1,-1,-1)),(-14,(1,-1,0,-1,-1,0)),(-10,(1,-1,0,0,-1,-1)),(-99,(1,-1,0,0,-1,0)),(-10,(1,-1,0,0,-1,1)),(1,(1,-1,1,-1,-1,-1)),(-3,(1,-1,1,-1,-1,0)),(-1,(1,-1,1,0,-1,-1)),(-7,(1,-1,1,0,-1,0)),(7,(1,0,-1,0,-1,0)),(1,(1,0,-1,0,-1,1)),(3,(1,0,0,-1,-1,-1)),(14,(1,0,0,-1,-1,0)),(10,(1,0,0,0,-1,-1)),(99,(1,0,0,0,-1,0)),(10,(1,0,0,0,-1,1)),(-1,(1,0,1,-1,-1,-1))]
def typedRowShape32_648 : LPoly := [(3,(1,0,1,-1,-1,0)),(1,(1,0,1,0,-1,-1)),(7,(1,0,1,0,-1,0))]
def typedRowShape32_649 : LPoly := ((typedRowShape32_644++typedRowShape32_645)++(typedRowShape32_646++(typedRowShape32_647++typedRowShape32_648)))
def typedRowShape32_650 : LPoly := [(-4,(-1,-1,-1,0,0,0)),(-2,(-1,-1,-1,0,0,1)),(-2,(-1,-1,0,-1,0,-1)),(-4,(-1,-1,0,-1,0,0)),(-2,(-1,-1,0,0,0,-1)),(-13,(-1,-1,0,0,0,0)),(-2,(-1,-1,0,0,0,1)),(1,(-1,-1,1,-1,0,-1)),(-2,(-1,-1,1,-1,0,0)),(-2,(-1,-1,1,0,0,-1)),(-4,(-1,-1,1,0,0,0)),(2,(-1,0,-1,0,1,0)),(2,(-1,0,-1,0,1,1)),(2,(-1,0,-1,1,1,0)),(-1,(-1,0,-1,1,1,1)),(4,(-1,0,0,0,1,-1)),(13,(-1,0,0,0,1,0)),(4,(-1,0,0,0,1,1)),(4,(-1,0,0,1,1,0)),(2,(-1,0,0,1,1,1))]
def typedRowShape32_651 : LPoly := [(2,(-1,0,1,0,1,-1)),(2,(-1,0,1,0,1,0)),(1,(0,-1,-1,0,-1,0)),(1,(0,-1,-1,0,-1,1)),(-6,(0,-1,-1,0,0,0)),(-4,(0,-1,-1,0,0,1)),(-2,(0,-1,-1,1,0,0)),(1,(0,-1,-1,1,0,1)),(-2,(0,-1,0,-1,-1,-1)),(-4,(0,-1,0,-1,-1,0)),(-2,(0,-1,0,-1,0,-1)),(-4,(0,-1,0,-1,0,0)),(1,(0,-1,0,0,-1,-1)),(3,(0,-1,0,0,-1,0)),(1,(0,-1,0,0,-1,1)),(-6,(0,-1,0,0,0,-1)),(-26,(0,-1,0,0,0,0)),(-6,(0,-1,0,0,0,1)),(-4,(0,-1,0,1,0,0)),(-2,(0,-1,0,1,0,1))]
def typedRowShape32_652 : LPoly := [(1,(0,-1,1,-1,-1,-1)),(-2,(0,-1,1,-1,-1,0)),(1,(0,-1,1,-1,0,-1)),(-2,(0,-1,1,-1,0,0)),(1,(0,-1,1,0,-1,-1)),(1,(0,-1,1,0,-1,0)),(-4,(0,-1,1,0,0,-1)),(-6,(0,-1,1,0,0,0)),(23,(0,0,-1,0,0,0)),(15,(0,0,-1,0,0,1)),(4,(0,0,-1,1,0,0)),(-2,(0,0,-1,1,0,1)),(4,(0,0,0,-1,0,-1)),(8,(0,0,0,-1,0,0)),(25,(0,0,0,0,0,-1)),(116,(0,0,0,0,0,0)),(25,(0,0,0,0,0,1)),(8,(0,0,0,1,0,0)),(4,(0,0,0,1,0,1)),(-2,(0,0,1,-1,0,-1))]
def typedRowShape32_653 : LPoly := [(4,(0,0,1,-1,0,0)),(15,(0,0,1,0,0,-1)),(23,(0,0,1,0,0,0)),(-2,(1,-1,-1,0,-1,0)),(-2,(1,-1,-1,0,-1,1)),(-2,(1,-1,0,-1,-1,-1)),(-4,(1,-1,0,-1,-1,0)),(-4,(1,-1,0,0,-1,-1)),(-13,(1,-1,0,0,-1,0)),(-4,(1,-1,0,0,-1,1)),(1,(1,-1,1,-1,-1,-1)),(-2,(1,-1,1,-1,-1,0)),(-2,(1,-1,1,0,-1,-1)),(-2,(1,-1,1,0,-1,0)),(2,(1,0,-1,0,-1,0)),(2,(1,0,-1,0,-1,1)),(2,(1,0,0,-1,-1,-1)),(4,(1,0,0,-1,-1,0)),(4,(1,0,0,0,-1,-1)),(13,(1,0,0,0,-1,0))]
def typedRowShape32_654 : LPoly := [(4,(1,0,0,0,-1,1)),(-1,(1,0,1,-1,-1,-1)),(2,(1,0,1,-1,-1,0)),(2,(1,0,1,0,-1,-1)),(2,(1,0,1,0,-1,0))]
def typedRowShape32_655 : LPoly := ((typedRowShape32_650++typedRowShape32_651)++(typedRowShape32_652++(typedRowShape32_653++typedRowShape32_654)))
def SixDet32S1_0_2_3_4_5_6_7_8_9_10Val : UPoly := [(1,typedRowShape32_627),(2,typedRowShape32_628),(3,typedRowShape32_629),(4,typedRowShape32_630),(5,typedRowShape32_631),(6,typedRowShape32_634),(7,typedRowShape32_638),(8,typedRowShape32_643),(9,typedRowShape32_649),(10,typedRowShape32_655)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S1_0_2_3_4_5_6_7_8_9_10 : detFuel 10 SixDet32M [0, 2, 3, 4, 5, 6, 7, 8, 9, 10] 1 = SixDet32S1_0_2_3_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 9 SixDet32M [2, 3, 4, 5, 6, 7, 8, 9, 10] 2)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 9 SixDet32M [0, 3, 4, 5, 6, 7, 8, 9, 10] 2))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 9 SixDet32M [0, 2, 4, 5, 6, 7, 8, 9, 10] 2)) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 9 SixDet32M [0, 2, 3, 5, 6, 7, 8, 9, 10] 2))) ([])))) = SixDet32S1_0_2_3_4_5_6_7_8_9_10Val
  rw [SixDet32S2_2_3_4_5_6_7_8_9_10, SixDet32S2_0_3_4_5_6_7_8_9_10, SixDet32S2_0_2_4_5_6_7_8_9_10, SixDet32S2_0_2_3_5_6_7_8_9_10]
  all_goals decide +kernel

def typedRowShape32_656 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRowShape32_657 : LPoly := [(26,(0,0,0,0,0,0))]
def typedRowShape32_658 : LPoly := [(285,(0,0,0,0,0,0))]
def typedRowShape32_659 : LPoly := [(1,(-1,0,0,0,0,0)),(1,(-1,0,0,0,1,0)),(1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,-1)),(1722,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(1,(0,0,0,1,0,0)),(1,(0,0,1,0,0,0)),(1,(1,0,0,0,-1,0)),(1,(1,0,0,0,0,0))]
def typedRowShape32_660 : LPoly := [(16,(-1,0,0,0,0,0)),(16,(-1,0,0,0,1,0)),(17,(0,0,-1,0,0,0)),(14,(0,0,0,-1,0,0)),(17,(0,0,0,0,0,-1)),(6293,(0,0,0,0,0,0)),(17,(0,0,0,0,0,1)),(14,(0,0,0,1,0,0)),(17,(0,0,1,0,0,0)),(16,(1,0,0,0,-1,0)),(16,(1,0,0,0,0,0))]
def typedRowShape32_661 : LPoly := [(1,(-1,0,0,-1,0,0)),(100,(-1,0,0,0,0,0)),(100,(-1,0,0,0,1,0)),(1,(-1,0,0,1,1,0)),(113,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(1,(0,0,-1,1,0,0)),(1,(0,0,0,-1,0,-1)),(77,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,0)),(113,(0,0,0,0,0,-1)),(14360,(0,0,0,0,0,0)),(113,(0,0,0,0,0,1)),(1,(0,0,0,0,1,0)),(77,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(1,(0,0,1,-1,0,0)),(1,(0,0,1,0,0,-1)),(113,(0,0,1,0,0,0)),(1,(1,0,0,-1,-1,0))]
def typedRowShape32_662 : LPoly := [(100,(1,0,0,0,-1,0)),(100,(1,0,0,0,0,0)),(1,(1,0,0,1,0,0))]
def typedRowShape32_663 : LPoly := (typedRowShape32_661++typedRowShape32_662)
def typedRowShape32_664 : LPoly := [(1,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,1,0)),(9,(-1,0,0,-1,0,0)),(1,(-1,0,0,0,0,-1)),(312,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1)),(1,(-1,0,0,0,1,-1)),(312,(-1,0,0,0,1,0)),(1,(-1,0,0,0,1,1)),(9,(-1,0,0,1,1,0)),(1,(-1,0,1,0,0,0)),(1,(-1,0,1,0,1,0)),(376,(0,0,-1,0,0,0)),(13,(0,0,-1,0,0,1)),(10,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,0,1)),(-1,(0,0,0,-1,-1,0)),(10,(0,0,0,-1,0,-1)),(212,(0,0,0,-1,0,0)),(11,(0,0,0,0,-1,0))]
def typedRowShape32_665 : LPoly := [(376,(0,0,0,0,0,-1)),(20393,(0,0,0,0,0,0)),(376,(0,0,0,0,0,1)),(11,(0,0,0,0,1,0)),(212,(0,0,0,1,0,0)),(10,(0,0,0,1,0,1)),(-1,(0,0,0,1,1,0)),(-1,(0,0,1,-1,0,-1)),(10,(0,0,1,-1,0,0)),(13,(0,0,1,0,0,-1)),(376,(0,0,1,0,0,0)),(1,(1,0,-1,0,-1,0)),(1,(1,0,-1,0,0,0)),(9,(1,0,0,-1,-1,0)),(1,(1,0,0,0,-1,-1)),(312,(1,0,0,0,-1,0)),(1,(1,0,0,0,-1,1)),(1,(1,0,0,0,0,-1)),(312,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1))]
def typedRowShape32_666 : LPoly := [(9,(1,0,0,1,0,0)),(1,(1,0,1,0,-1,0)),(1,(1,0,1,0,0,0))]
def typedRowShape32_667 : LPoly := (typedRowShape32_664++(typedRowShape32_665++typedRowShape32_666))
def typedRowShape32_668 : LPoly := [(8,(-1,0,-1,0,0,0)),(7,(-1,0,-1,0,1,0)),(1,(-1,0,-1,1,1,0)),(1,(-1,0,0,-1,0,-1)),(29,(-1,0,0,-1,0,0)),(7,(-1,0,0,0,0,-1)),(512,(-1,0,0,0,0,0)),(7,(-1,0,0,0,0,1)),(8,(-1,0,0,0,1,-1)),(512,(-1,0,0,0,1,0)),(8,(-1,0,0,0,1,1)),(29,(-1,0,0,1,1,0)),(1,(-1,0,0,1,1,1)),(1,(-1,0,1,-1,0,0)),(8,(-1,0,1,0,0,0)),(7,(-1,0,1,0,1,0)),(663,(0,0,-1,0,0,0)),(60,(0,0,-1,0,0,1)),(35,(0,0,-1,1,0,0)),(-8,(0,0,-1,1,0,1))]
def typedRowShape32_669 : LPoly := [(-6,(0,0,0,-1,-1,0)),(35,(0,0,0,-1,0,-1)),(309,(0,0,0,-1,0,0)),(41,(0,0,0,0,-1,0)),(663,(0,0,0,0,0,-1)),(17428,(0,0,0,0,0,0)),(663,(0,0,0,0,0,1)),(41,(0,0,0,0,1,0)),(309,(0,0,0,1,0,0)),(35,(0,0,0,1,0,1)),(-6,(0,0,0,1,1,0)),(-8,(0,0,1,-1,0,-1)),(35,(0,0,1,-1,0,0)),(60,(0,0,1,0,0,-1)),(663,(0,0,1,0,0,0)),(7,(1,0,-1,0,-1,0)),(8,(1,0,-1,0,0,0)),(1,(1,0,-1,1,0,0)),(1,(1,0,0,-1,-1,-1)),(29,(1,0,0,-1,-1,0))]
def typedRowShape32_670 : LPoly := [(8,(1,0,0,0,-1,-1)),(512,(1,0,0,0,-1,0)),(8,(1,0,0,0,-1,1)),(7,(1,0,0,0,0,-1)),(512,(1,0,0,0,0,0)),(7,(1,0,0,0,0,1)),(29,(1,0,0,1,0,0)),(1,(1,0,0,1,0,1)),(1,(1,0,1,-1,-1,0)),(7,(1,0,1,0,-1,0)),(8,(1,0,1,0,0,0))]
def typedRowShape32_671 : LPoly := (typedRowShape32_668++(typedRowShape32_669++typedRowShape32_670))
def typedRowShape32_672 : LPoly := [(21,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,0,1)),(16,(-1,0,-1,0,1,0)),(1,(-1,0,-1,0,1,1)),(5,(-1,0,-1,1,1,0)),(-1,(-1,0,-1,1,1,1)),(5,(-1,0,0,-1,0,-1)),(40,(-1,0,0,-1,0,0)),(16,(-1,0,0,0,0,-1)),(424,(-1,0,0,0,0,0)),(16,(-1,0,0,0,0,1)),(21,(-1,0,0,0,1,-1)),(424,(-1,0,0,0,1,0)),(21,(-1,0,0,0,1,1)),(40,(-1,0,0,1,1,0)),(5,(-1,0,0,1,1,1)),(-1,(-1,0,1,-1,0,-1)),(5,(-1,0,1,-1,0,0)),(1,(-1,0,1,0,0,-1)),(21,(-1,0,1,0,0,0))]
def typedRowShape32_673 : LPoly := [(1,(-1,0,1,0,1,-1)),(16,(-1,0,1,0,1,0)),(1,(0,0,-1,0,-1,0)),(601,(0,0,-1,0,0,0)),(120,(0,0,-1,0,0,1)),(1,(0,0,-1,0,1,0)),(52,(0,0,-1,1,0,0)),(-19,(0,0,-1,1,0,1)),(-1,(0,0,-1,1,1,0)),(-1,(0,0,0,-1,-1,-1)),(-10,(0,0,0,-1,-1,0)),(52,(0,0,0,-1,0,-1)),(234,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,-1)),(61,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1)),(601,(0,0,0,0,0,-1)),(8357,(0,0,0,0,0,0)),(601,(0,0,0,0,0,1)),(1,(0,0,0,0,1,-1))]
def typedRowShape32_674 : LPoly := [(61,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(234,(0,0,0,1,0,0)),(52,(0,0,0,1,0,1)),(-10,(0,0,0,1,1,0)),(-1,(0,0,0,1,1,1)),(-1,(0,0,1,-1,-1,0)),(-19,(0,0,1,-1,0,-1)),(52,(0,0,1,-1,0,0)),(1,(0,0,1,0,-1,0)),(120,(0,0,1,0,0,-1)),(601,(0,0,1,0,0,0)),(1,(0,0,1,0,1,0)),(16,(1,0,-1,0,-1,0)),(1,(1,0,-1,0,-1,1)),(21,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(5,(1,0,-1,1,0,0)),(-1,(1,0,-1,1,0,1)),(5,(1,0,0,-1,-1,-1))]
def typedRowShape32_675 : LPoly := [(40,(1,0,0,-1,-1,0)),(21,(1,0,0,0,-1,-1)),(424,(1,0,0,0,-1,0)),(21,(1,0,0,0,-1,1)),(16,(1,0,0,0,0,-1)),(424,(1,0,0,0,0,0)),(16,(1,0,0,0,0,1)),(40,(1,0,0,1,0,0)),(5,(1,0,0,1,0,1)),(-1,(1,0,1,-1,-1,-1)),(5,(1,0,1,-1,-1,0)),(1,(1,0,1,0,-1,-1)),(16,(1,0,1,0,-1,0)),(1,(1,0,1,0,0,-1)),(21,(1,0,1,0,0,0))]
def typedRowShape32_676 : LPoly := ((typedRowShape32_672++typedRowShape32_673)++(typedRowShape32_674++typedRowShape32_675))
def typedRowShape32_677 : LPoly := [(20,(-1,0,-1,0,0,0)),(4,(-1,0,-1,0,0,1)),(13,(-1,0,-1,0,1,0)),(4,(-1,0,-1,0,1,1)),(7,(-1,0,-1,1,1,0)),(-3,(-1,0,-1,1,1,1)),(7,(-1,0,0,-1,0,-1)),(22,(-1,0,0,-1,0,0)),(13,(-1,0,0,0,0,-1)),(153,(-1,0,0,0,0,0)),(13,(-1,0,0,0,0,1)),(20,(-1,0,0,0,1,-1)),(153,(-1,0,0,0,1,0)),(20,(-1,0,0,0,1,1)),(22,(-1,0,0,1,1,0)),(7,(-1,0,0,1,1,1)),(-3,(-1,0,1,-1,0,-1)),(7,(-1,0,1,-1,0,0)),(4,(-1,0,1,0,0,-1)),(20,(-1,0,1,0,0,0))]
def typedRowShape32_678 : LPoly := [(4,(-1,0,1,0,1,-1)),(13,(-1,0,1,0,1,0)),(3,(0,0,-1,0,-1,0)),(250,(0,0,-1,0,0,0)),(99,(0,0,-1,0,0,1)),(3,(0,0,-1,0,1,0)),(31,(0,0,-1,1,0,0)),(-14,(0,0,-1,1,0,1)),(-2,(0,0,-1,1,1,0)),(1,(0,0,-1,1,1,1)),(-2,(0,0,0,-1,-1,-1)),(-4,(0,0,0,-1,-1,0)),(31,(0,0,0,-1,0,-1)),(86,(0,0,0,-1,0,0)),(3,(0,0,0,0,-1,-1)),(31,(0,0,0,0,-1,0)),(3,(0,0,0,0,-1,1)),(250,(0,0,0,0,0,-1)),(1972,(0,0,0,0,0,0)),(250,(0,0,0,0,0,1))]
def typedRowShape32_679 : LPoly := [(3,(0,0,0,0,1,-1)),(31,(0,0,0,0,1,0)),(3,(0,0,0,0,1,1)),(86,(0,0,0,1,0,0)),(31,(0,0,0,1,0,1)),(-4,(0,0,0,1,1,0)),(-2,(0,0,0,1,1,1)),(1,(0,0,1,-1,-1,-1)),(-2,(0,0,1,-1,-1,0)),(-14,(0,0,1,-1,0,-1)),(31,(0,0,1,-1,0,0)),(3,(0,0,1,0,-1,0)),(99,(0,0,1,0,0,-1)),(250,(0,0,1,0,0,0)),(3,(0,0,1,0,1,0)),(13,(1,0,-1,0,-1,0)),(4,(1,0,-1,0,-1,1)),(20,(1,0,-1,0,0,0)),(4,(1,0,-1,0,0,1)),(7,(1,0,-1,1,0,0))]
def typedRowShape32_680 : LPoly := [(-3,(1,0,-1,1,0,1)),(7,(1,0,0,-1,-1,-1)),(22,(1,0,0,-1,-1,0)),(20,(1,0,0,0,-1,-1)),(153,(1,0,0,0,-1,0)),(20,(1,0,0,0,-1,1)),(13,(1,0,0,0,0,-1)),(153,(1,0,0,0,0,0)),(13,(1,0,0,0,0,1)),(22,(1,0,0,1,0,0)),(7,(1,0,0,1,0,1)),(-3,(1,0,1,-1,-1,-1)),(7,(1,0,1,-1,-1,0)),(4,(1,0,1,0,-1,-1)),(13,(1,0,1,0,-1,0)),(4,(1,0,1,0,0,-1)),(20,(1,0,1,0,0,0))]
def typedRowShape32_681 : LPoly := ((typedRowShape32_677++typedRowShape32_678)++(typedRowShape32_679++typedRowShape32_680))
def typedRowShape32_682 : LPoly := [(5,(-1,0,-1,0,0,0)),(3,(-1,0,-1,0,0,1)),(3,(-1,0,-1,0,1,0)),(3,(-1,0,-1,0,1,1)),(2,(-1,0,-1,1,1,0)),(-1,(-1,0,-1,1,1,1)),(2,(-1,0,0,-1,0,-1)),(4,(-1,0,0,-1,0,0)),(3,(-1,0,0,0,0,-1)),(16,(-1,0,0,0,0,0)),(3,(-1,0,0,0,0,1)),(5,(-1,0,0,0,1,-1)),(16,(-1,0,0,0,1,0)),(5,(-1,0,0,0,1,1)),(4,(-1,0,0,1,1,0)),(2,(-1,0,0,1,1,1)),(-1,(-1,0,1,-1,0,-1)),(2,(-1,0,1,-1,0,0)),(3,(-1,0,1,0,0,-1)),(5,(-1,0,1,0,0,0))]
def typedRowShape32_683 : LPoly := [(3,(-1,0,1,0,1,-1)),(3,(-1,0,1,0,1,0)),(1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,-1,1)),(37,(0,0,-1,0,0,0)),(25,(0,0,-1,0,0,1)),(1,(0,0,-1,0,1,0)),(1,(0,0,-1,0,1,1)),(6,(0,0,-1,1,0,0)),(-3,(0,0,-1,1,0,1)),(6,(0,0,0,-1,0,-1)),(12,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,-1)),(3,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1)),(37,(0,0,0,0,0,-1)),(167,(0,0,0,0,0,0)),(37,(0,0,0,0,0,1)),(1,(0,0,0,0,1,-1)),(3,(0,0,0,0,1,0))]
def typedRowShape32_684 : LPoly := [(1,(0,0,0,0,1,1)),(12,(0,0,0,1,0,0)),(6,(0,0,0,1,0,1)),(-3,(0,0,1,-1,0,-1)),(6,(0,0,1,-1,0,0)),(1,(0,0,1,0,-1,-1)),(1,(0,0,1,0,-1,0)),(25,(0,0,1,0,0,-1)),(37,(0,0,1,0,0,0)),(1,(0,0,1,0,1,-1)),(1,(0,0,1,0,1,0)),(3,(1,0,-1,0,-1,0)),(3,(1,0,-1,0,-1,1)),(5,(1,0,-1,0,0,0)),(3,(1,0,-1,0,0,1)),(2,(1,0,-1,1,0,0)),(-1,(1,0,-1,1,0,1)),(2,(1,0,0,-1,-1,-1)),(4,(1,0,0,-1,-1,0)),(5,(1,0,0,0,-1,-1))]
def typedRowShape32_685 : LPoly := [(16,(1,0,0,0,-1,0)),(5,(1,0,0,0,-1,1)),(3,(1,0,0,0,0,-1)),(16,(1,0,0,0,0,0)),(3,(1,0,0,0,0,1)),(4,(1,0,0,1,0,0)),(2,(1,0,0,1,0,1)),(-1,(1,0,1,-1,-1,-1)),(2,(1,0,1,-1,-1,0)),(3,(1,0,1,0,-1,-1)),(3,(1,0,1,0,-1,0)),(3,(1,0,1,0,0,-1)),(5,(1,0,1,0,0,0))]
def typedRowShape32_686 : LPoly := ((typedRowShape32_682++typedRowShape32_683)++(typedRowShape32_684++typedRowShape32_685))
def SixDet32S1_1_2_3_4_5_6_7_8_9_10Val : UPoly := [(0,typedRowShape32_656),(1,typedRowShape32_657),(2,typedRowShape32_658),(3,typedRowShape32_659),(4,typedRowShape32_660),(5,typedRowShape32_663),(6,typedRowShape32_667),(7,typedRowShape32_671),(8,typedRowShape32_676),(9,typedRowShape32_681),(10,typedRowShape32_686)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S1_1_2_3_4_5_6_7_8_9_10 : detFuel 10 SixDet32M [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] 1 = SixDet32S1_1_2_3_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.diag 3) (detFuel 9 SixDet32M [2, 3, 4, 5, 6, 7, 8, 9, 10] 2)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 9 SixDet32M [1, 3, 4, 5, 6, 7, 8, 9, 10] 2))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 9 SixDet32M [1, 2, 4, 5, 6, 7, 8, 9, 10] 2)) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 9 SixDet32M [1, 2, 3, 5, 6, 7, 8, 9, 10] 2))) ([])))) = SixDet32S1_1_2_3_4_5_6_7_8_9_10Val
  rw [SixDet32S2_2_3_4_5_6_7_8_9_10, SixDet32S2_1_3_4_5_6_7_8_9_10, SixDet32S2_1_2_4_5_6_7_8_9_10, SixDet32S2_1_2_3_5_6_7_8_9_10]
  all_goals decide +kernel

def typedRowShape32_687 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRowShape32_688 : LPoly := [(28,(0,0,0,0,0,0))]
def typedRowShape32_689 : LPoly := [(337,(0,0,0,0,0,0))]
def typedRowShape32_690 : LPoly := [(1,(-1,0,0,0,0,0)),(1,(-1,0,0,0,1,0)),(1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,-1)),(2292,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(1,(0,0,0,1,0,0)),(1,(0,0,1,0,0,0)),(1,(1,0,0,0,-1,0)),(1,(1,0,0,0,0,0))]
def typedRowShape32_691 : LPoly := [(18,(-1,0,0,0,0,0)),(18,(-1,0,0,0,1,0)),(19,(0,0,-1,0,0,0)),(16,(0,0,0,-1,0,0)),(19,(0,0,0,0,0,-1)),(9737,(0,0,0,0,0,0)),(19,(0,0,0,0,0,1)),(16,(0,0,0,1,0,0)),(19,(0,0,1,0,0,0)),(18,(1,0,0,0,-1,0)),(18,(1,0,0,0,0,0))]
def typedRowShape32_692 : LPoly := [(1,(-1,0,0,-1,0,0)),(132,(-1,0,0,0,0,0)),(132,(-1,0,0,0,1,0)),(1,(-1,0,0,1,1,0)),(147,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(1,(0,0,-1,1,0,0)),(1,(0,0,0,-1,0,-1)),(105,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,0)),(147,(0,0,0,0,0,-1)),(26946,(0,0,0,0,0,0)),(147,(0,0,0,0,0,1)),(1,(0,0,0,0,1,0)),(105,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(1,(0,0,1,-1,0,0)),(1,(0,0,1,0,0,-1)),(147,(0,0,1,0,0,0)),(1,(1,0,0,-1,-1,0))]
def typedRowShape32_693 : LPoly := [(132,(1,0,0,0,-1,0)),(132,(1,0,0,0,0,0)),(1,(1,0,0,1,0,0))]
def typedRowShape32_694 : LPoly := (typedRowShape32_692++typedRowShape32_693)
def typedRowShape32_695 : LPoly := [(1,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,1,0)),(11,(-1,0,0,-1,0,0)),(1,(-1,0,0,0,0,-1)),(512,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1)),(1,(-1,0,0,0,1,-1)),(512,(-1,0,0,0,1,0)),(1,(-1,0,0,0,1,1)),(11,(-1,0,0,1,1,0)),(1,(-1,0,1,0,0,0)),(1,(-1,0,1,0,1,0)),(602,(0,0,-1,0,0,0)),(15,(0,0,-1,0,0,1)),(12,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,0,1)),(-1,(0,0,0,-1,-1,0)),(12,(0,0,0,-1,0,-1)),(366,(0,0,0,-1,0,0)),(13,(0,0,0,0,-1,0))]
def typedRowShape32_696 : LPoly := [(602,(0,0,0,0,0,-1)),(49113,(0,0,0,0,0,0)),(602,(0,0,0,0,0,1)),(13,(0,0,0,0,1,0)),(366,(0,0,0,1,0,0)),(12,(0,0,0,1,0,1)),(-1,(0,0,0,1,1,0)),(-1,(0,0,1,-1,0,-1)),(12,(0,0,1,-1,0,0)),(15,(0,0,1,0,0,-1)),(602,(0,0,1,0,0,0)),(1,(1,0,-1,0,-1,0)),(1,(1,0,-1,0,0,0)),(11,(1,0,0,-1,-1,0)),(1,(1,0,0,0,-1,-1)),(512,(1,0,0,0,-1,0)),(1,(1,0,0,0,-1,1)),(1,(1,0,0,0,0,-1)),(512,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1))]
def typedRowShape32_697 : LPoly := [(11,(1,0,0,1,0,0)),(1,(1,0,1,0,-1,0)),(1,(1,0,1,0,0,0))]
def typedRowShape32_698 : LPoly := (typedRowShape32_695++(typedRowShape32_696++typedRowShape32_697))
def typedRowShape32_699 : LPoly := [(10,(-1,0,-1,0,0,0)),(9,(-1,0,-1,0,1,0)),(1,(-1,0,-1,1,1,0)),(1,(-1,0,0,-1,0,-1)),(47,(-1,0,0,-1,0,0)),(9,(-1,0,0,0,0,-1)),(1136,(-1,0,0,0,0,0)),(9,(-1,0,0,0,0,1)),(10,(-1,0,0,0,1,-1)),(1136,(-1,0,0,0,1,0)),(10,(-1,0,0,0,1,1)),(47,(-1,0,0,1,1,0)),(1,(-1,0,0,1,1,1)),(1,(-1,0,1,-1,0,0)),(10,(-1,0,1,0,0,0)),(9,(-1,0,1,0,1,0)),(1415,(0,0,-1,0,0,0)),(86,(0,0,-1,0,0,1)),(55,(0,0,-1,1,0,0)),(-10,(0,0,-1,1,0,1))]
def typedRowShape32_700 : LPoly := [(-8,(0,0,0,-1,-1,0)),(55,(0,0,0,-1,0,-1)),(733,(0,0,0,-1,0,0)),(63,(0,0,0,0,-1,0)),(1415,(0,0,0,0,0,-1)),(58214,(0,0,0,0,0,0)),(1415,(0,0,0,0,0,1)),(63,(0,0,0,0,1,0)),(733,(0,0,0,1,0,0)),(55,(0,0,0,1,0,1)),(-8,(0,0,0,1,1,0)),(-10,(0,0,1,-1,0,-1)),(55,(0,0,1,-1,0,0)),(86,(0,0,1,0,0,-1)),(1415,(0,0,1,0,0,0)),(9,(1,0,-1,0,-1,0)),(10,(1,0,-1,0,0,0)),(1,(1,0,-1,1,0,0)),(1,(1,0,0,-1,-1,-1)),(47,(1,0,0,-1,-1,0))]
def typedRowShape32_701 : LPoly := [(10,(1,0,0,0,-1,-1)),(1136,(1,0,0,0,-1,0)),(10,(1,0,0,0,-1,1)),(9,(1,0,0,0,0,-1)),(1136,(1,0,0,0,0,0)),(9,(1,0,0,0,0,1)),(47,(1,0,0,1,0,0)),(1,(1,0,0,1,0,1)),(1,(1,0,1,-1,-1,0)),(9,(1,0,1,0,-1,0)),(10,(1,0,1,0,0,0))]
def typedRowShape32_702 : LPoly := (typedRowShape32_699++(typedRowShape32_700++typedRowShape32_701))
def typedRowShape32_703 : LPoly := [(37,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,0,1)),(30,(-1,0,-1,0,1,0)),(1,(-1,0,-1,0,1,1)),(7,(-1,0,-1,1,1,0)),(-1,(-1,0,-1,1,1,1)),(7,(-1,0,0,-1,0,-1)),(98,(-1,0,0,-1,0,0)),(30,(-1,0,0,0,0,-1)),(1448,(-1,0,0,0,0,0)),(30,(-1,0,0,0,0,1)),(37,(-1,0,0,0,1,-1)),(1448,(-1,0,0,0,1,0)),(37,(-1,0,0,0,1,1)),(98,(-1,0,0,1,1,0)),(7,(-1,0,0,1,1,1)),(-1,(-1,0,1,-1,0,-1)),(7,(-1,0,1,-1,0,0)),(1,(-1,0,1,0,0,-1)),(37,(-1,0,1,0,0,0))]
def typedRowShape32_704 : LPoly := [(1,(-1,0,1,0,1,-1)),(30,(-1,0,1,0,1,0)),(1,(0,0,-1,0,-1,0)),(1927,(0,0,-1,0,0,0)),(240,(0,0,-1,0,0,1)),(1,(0,0,-1,0,1,0)),(122,(0,0,-1,1,0,0)),(-35,(0,0,-1,1,0,1)),(-1,(0,0,-1,1,1,0)),(-1,(0,0,0,-1,-1,-1)),(-22,(0,0,0,-1,-1,0)),(122,(0,0,0,-1,0,-1)),(852,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,-1)),(143,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1)),(1927,(0,0,0,0,0,-1)),(43213,(0,0,0,0,0,0)),(1927,(0,0,0,0,0,1)),(1,(0,0,0,0,1,-1))]
def typedRowShape32_705 : LPoly := [(143,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(852,(0,0,0,1,0,0)),(122,(0,0,0,1,0,1)),(-22,(0,0,0,1,1,0)),(-1,(0,0,0,1,1,1)),(-1,(0,0,1,-1,-1,0)),(-35,(0,0,1,-1,0,-1)),(122,(0,0,1,-1,0,0)),(1,(0,0,1,0,-1,0)),(240,(0,0,1,0,0,-1)),(1927,(0,0,1,0,0,0)),(1,(0,0,1,0,1,0)),(30,(1,0,-1,0,-1,0)),(1,(1,0,-1,0,-1,1)),(37,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(7,(1,0,-1,1,0,0)),(-1,(1,0,-1,1,0,1)),(7,(1,0,0,-1,-1,-1))]
def typedRowShape32_706 : LPoly := [(98,(1,0,0,-1,-1,0)),(37,(1,0,0,0,-1,-1)),(1448,(1,0,0,0,-1,0)),(37,(1,0,0,0,-1,1)),(30,(1,0,0,0,0,-1)),(1448,(1,0,0,0,0,0)),(30,(1,0,0,0,0,1)),(98,(1,0,0,1,0,0)),(7,(1,0,0,1,0,1)),(-1,(1,0,1,-1,-1,-1)),(7,(1,0,1,-1,-1,0)),(1,(1,0,1,0,-1,-1)),(30,(1,0,1,0,-1,0)),(1,(1,0,1,0,0,-1)),(37,(1,0,1,0,0,0))]
def typedRowShape32_707 : LPoly := ((typedRowShape32_703++typedRowShape32_704)++(typedRowShape32_705++typedRowShape32_706))
def typedRowShape32_708 : LPoly := [(62,(-1,0,-1,0,0,0)),(6,(-1,0,-1,0,0,1)),(45,(-1,0,-1,0,1,0)),(6,(-1,0,-1,0,1,1)),(17,(-1,0,-1,1,1,0)),(-5,(-1,0,-1,1,1,1)),(17,(-1,0,0,-1,0,-1)),(102,(-1,0,0,-1,0,0)),(45,(-1,0,0,0,0,-1)),(1001,(-1,0,0,0,0,0)),(45,(-1,0,0,0,0,1)),(62,(-1,0,0,0,1,-1)),(1001,(-1,0,0,0,1,0)),(62,(-1,0,0,0,1,1)),(102,(-1,0,0,1,1,0)),(17,(-1,0,0,1,1,1)),(-5,(-1,0,1,-1,0,-1)),(17,(-1,0,1,-1,0,0)),(6,(-1,0,1,0,0,-1)),(62,(-1,0,1,0,0,0))]
def typedRowShape32_709 : LPoly := [(6,(-1,0,1,0,1,-1)),(45,(-1,0,1,0,1,0)),(5,(0,0,-1,0,-1,0)),(1452,(0,0,-1,0,0,0)),(339,(0,0,-1,0,0,1)),(5,(0,0,-1,0,1,0)),(135,(0,0,-1,1,0,0)),(-52,(0,0,-1,1,0,1)),(-4,(0,0,-1,1,1,0)),(1,(0,0,-1,1,1,1)),(-4,(0,0,0,-1,-1,-1)),(-24,(0,0,0,-1,-1,0)),(135,(0,0,0,-1,0,-1)),(554,(0,0,0,-1,0,0)),(5,(0,0,0,0,-1,-1)),(153,(0,0,0,0,-1,0)),(5,(0,0,0,0,-1,1)),(1452,(0,0,0,0,0,-1)),(18686,(0,0,0,0,0,0)),(1452,(0,0,0,0,0,1))]
def typedRowShape32_710 : LPoly := [(5,(0,0,0,0,1,-1)),(153,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(554,(0,0,0,1,0,0)),(135,(0,0,0,1,0,1)),(-24,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(1,(0,0,1,-1,-1,-1)),(-4,(0,0,1,-1,-1,0)),(-52,(0,0,1,-1,0,-1)),(135,(0,0,1,-1,0,0)),(5,(0,0,1,0,-1,0)),(339,(0,0,1,0,0,-1)),(1452,(0,0,1,0,0,0)),(5,(0,0,1,0,1,0)),(45,(1,0,-1,0,-1,0)),(6,(1,0,-1,0,-1,1)),(62,(1,0,-1,0,0,0)),(6,(1,0,-1,0,0,1)),(17,(1,0,-1,1,0,0))]
def typedRowShape32_711 : LPoly := [(-5,(1,0,-1,1,0,1)),(17,(1,0,0,-1,-1,-1)),(102,(1,0,0,-1,-1,0)),(62,(1,0,0,0,-1,-1)),(1001,(1,0,0,0,-1,0)),(62,(1,0,0,0,-1,1)),(45,(1,0,0,0,0,-1)),(1001,(1,0,0,0,0,0)),(45,(1,0,0,0,0,1)),(102,(1,0,0,1,0,0)),(17,(1,0,0,1,0,1)),(-5,(1,0,1,-1,-1,-1)),(17,(1,0,1,-1,-1,0)),(6,(1,0,1,0,-1,-1)),(45,(1,0,1,0,-1,0)),(6,(1,0,1,0,0,-1)),(62,(1,0,1,0,0,0))]
def typedRowShape32_712 : LPoly := ((typedRowShape32_708++typedRowShape32_709)++(typedRowShape32_710++typedRowShape32_711))
def typedRowShape32_713 : LPoly := [(45,(-1,0,-1,0,0,0)),(11,(-1,0,-1,0,0,1)),(29,(-1,0,-1,0,1,0)),(11,(-1,0,-1,0,1,1)),(16,(-1,0,-1,1,1,0)),(-7,(-1,0,-1,1,1,1)),(16,(-1,0,0,-1,0,-1)),(48,(-1,0,0,-1,0,0)),(29,(-1,0,0,0,0,-1)),(322,(-1,0,0,0,0,0)),(29,(-1,0,0,0,0,1)),(45,(-1,0,0,0,1,-1)),(322,(-1,0,0,0,1,0)),(45,(-1,0,0,0,1,1)),(48,(-1,0,0,1,1,0)),(16,(-1,0,0,1,1,1)),(-7,(-1,0,1,-1,0,-1)),(16,(-1,0,1,-1,0,0)),(11,(-1,0,1,0,0,-1)),(45,(-1,0,1,0,0,0))]
def typedRowShape32_714 : LPoly := [(11,(-1,0,1,0,1,-1)),(29,(-1,0,1,0,1,0)),(7,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,-1,1)),(537,(0,0,-1,0,0,0)),(223,(0,0,-1,0,0,1)),(7,(0,0,-1,0,1,0)),(1,(0,0,-1,0,1,1)),(68,(0,0,-1,1,0,0)),(-31,(0,0,-1,1,0,1)),(-4,(0,0,-1,1,1,0)),(2,(0,0,-1,1,1,1)),(-4,(0,0,0,-1,-1,-1)),(-8,(0,0,0,-1,-1,0)),(68,(0,0,0,-1,0,-1)),(184,(0,0,0,-1,0,0)),(7,(0,0,0,0,-1,-1)),(65,(0,0,0,0,-1,0)),(7,(0,0,0,0,-1,1)),(537,(0,0,0,0,0,-1))]
def typedRowShape32_715 : LPoly := [(4111,(0,0,0,0,0,0)),(537,(0,0,0,0,0,1)),(7,(0,0,0,0,1,-1)),(65,(0,0,0,0,1,0)),(7,(0,0,0,0,1,1)),(184,(0,0,0,1,0,0)),(68,(0,0,0,1,0,1)),(-8,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(2,(0,0,1,-1,-1,-1)),(-4,(0,0,1,-1,-1,0)),(-31,(0,0,1,-1,0,-1)),(68,(0,0,1,-1,0,0)),(1,(0,0,1,0,-1,-1)),(7,(0,0,1,0,-1,0)),(223,(0,0,1,0,0,-1)),(537,(0,0,1,0,0,0)),(1,(0,0,1,0,1,-1)),(7,(0,0,1,0,1,0)),(29,(1,0,-1,0,-1,0))]
def typedRowShape32_716 : LPoly := [(11,(1,0,-1,0,-1,1)),(45,(1,0,-1,0,0,0)),(11,(1,0,-1,0,0,1)),(16,(1,0,-1,1,0,0)),(-7,(1,0,-1,1,0,1)),(16,(1,0,0,-1,-1,-1)),(48,(1,0,0,-1,-1,0)),(45,(1,0,0,0,-1,-1)),(322,(1,0,0,0,-1,0)),(45,(1,0,0,0,-1,1)),(29,(1,0,0,0,0,-1)),(322,(1,0,0,0,0,0)),(29,(1,0,0,0,0,1)),(48,(1,0,0,1,0,0)),(16,(1,0,0,1,0,1)),(-7,(1,0,1,-1,-1,-1)),(16,(1,0,1,-1,-1,0)),(11,(1,0,1,0,-1,-1)),(29,(1,0,1,0,-1,0)),(11,(1,0,1,0,0,-1))]
def typedRowShape32_717 : LPoly := [(45,(1,0,1,0,0,0))]
def typedRowShape32_718 : LPoly := ((typedRowShape32_713++typedRowShape32_714)++(typedRowShape32_715++(typedRowShape32_716++typedRowShape32_717)))
def typedRowShape32_719 : LPoly := [(10,(-1,0,-1,0,0,0)),(6,(-1,0,-1,0,0,1)),(6,(-1,0,-1,0,1,0)),(6,(-1,0,-1,0,1,1)),(4,(-1,0,-1,1,1,0)),(-2,(-1,0,-1,1,1,1)),(4,(-1,0,0,-1,0,-1)),(8,(-1,0,0,-1,0,0)),(6,(-1,0,0,0,0,-1)),(32,(-1,0,0,0,0,0)),(6,(-1,0,0,0,0,1)),(10,(-1,0,0,0,1,-1)),(32,(-1,0,0,0,1,0)),(10,(-1,0,0,0,1,1)),(8,(-1,0,0,1,1,0)),(4,(-1,0,0,1,1,1)),(-2,(-1,0,1,-1,0,-1)),(4,(-1,0,1,-1,0,0)),(6,(-1,0,1,0,0,-1)),(10,(-1,0,1,0,0,0))]
def typedRowShape32_720 : LPoly := [(6,(-1,0,1,0,1,-1)),(6,(-1,0,1,0,1,0)),(2,(0,0,-1,0,-1,0)),(2,(0,0,-1,0,-1,1)),(74,(0,0,-1,0,0,0)),(50,(0,0,-1,0,0,1)),(2,(0,0,-1,0,1,0)),(2,(0,0,-1,0,1,1)),(12,(0,0,-1,1,0,0)),(-6,(0,0,-1,1,0,1)),(12,(0,0,0,-1,0,-1)),(24,(0,0,0,-1,0,0)),(2,(0,0,0,0,-1,-1)),(6,(0,0,0,0,-1,0)),(2,(0,0,0,0,-1,1)),(74,(0,0,0,0,0,-1)),(334,(0,0,0,0,0,0)),(74,(0,0,0,0,0,1)),(2,(0,0,0,0,1,-1)),(6,(0,0,0,0,1,0))]
def typedRowShape32_721 : LPoly := [(2,(0,0,0,0,1,1)),(24,(0,0,0,1,0,0)),(12,(0,0,0,1,0,1)),(-6,(0,0,1,-1,0,-1)),(12,(0,0,1,-1,0,0)),(2,(0,0,1,0,-1,-1)),(2,(0,0,1,0,-1,0)),(50,(0,0,1,0,0,-1)),(74,(0,0,1,0,0,0)),(2,(0,0,1,0,1,-1)),(2,(0,0,1,0,1,0)),(6,(1,0,-1,0,-1,0)),(6,(1,0,-1,0,-1,1)),(10,(1,0,-1,0,0,0)),(6,(1,0,-1,0,0,1)),(4,(1,0,-1,1,0,0)),(-2,(1,0,-1,1,0,1)),(4,(1,0,0,-1,-1,-1)),(8,(1,0,0,-1,-1,0)),(10,(1,0,0,0,-1,-1))]
def typedRowShape32_722 : LPoly := [(32,(1,0,0,0,-1,0)),(10,(1,0,0,0,-1,1)),(6,(1,0,0,0,0,-1)),(32,(1,0,0,0,0,0)),(6,(1,0,0,0,0,1)),(8,(1,0,0,1,0,0)),(4,(1,0,0,1,0,1)),(-2,(1,0,1,-1,-1,-1)),(4,(1,0,1,-1,-1,0)),(6,(1,0,1,0,-1,-1)),(6,(1,0,1,0,-1,0)),(6,(1,0,1,0,0,-1)),(10,(1,0,1,0,0,0))]
def typedRowShape32_723 : LPoly := ((typedRowShape32_719++typedRowShape32_720)++(typedRowShape32_721++typedRowShape32_722))
def SixDet32RootTerm0Val : UPoly := [(0,typedRowShape32_687),(1,typedRowShape32_688),(2,typedRowShape32_689),(3,typedRowShape32_690),(4,typedRowShape32_691),(5,typedRowShape32_694),(6,typedRowShape32_698),(7,typedRowShape32_702),(8,typedRowShape32_707),(9,typedRowShape32_712),(10,typedRowShape32_718),(11,typedRowShape32_723)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32RootTerm0Eq : mulEntry (Entry.diag 2) SixDet32S1_1_2_3_4_5_6_7_8_9_10Val = SixDet32RootTerm0Val := by decide +kernel

def typedRowShape32_724 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRowShape32_725 : LPoly := [(1,(0,-1,0,0,0,0)),(-23,(0,0,0,0,0,0))]
def typedRowShape32_726 : LPoly := [(19,(0,-1,0,0,0,0)),(-219,(0,0,0,0,0,0))]
def typedRowShape32_727 : LPoly := [(1,(-1,-1,0,0,0,0)),(-1,(-1,0,0,0,1,0)),(144,(0,-1,0,0,0,0)),(-1,(0,0,-1,0,0,0)),(-1,(0,0,0,-1,0,0)),(-1,(0,0,0,0,0,-1)),(-1124,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(-1,(0,0,0,1,0,0)),(-1,(0,0,1,0,0,0)),(1,(1,-1,0,0,-1,0)),(-1,(1,0,0,0,-1,0))]
def typedRowShape32_728 : LPoly := [(14,(-1,-1,0,0,0,0)),(-14,(-1,0,0,0,1,0)),(1,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,0,0)),(-1,(0,-1,0,0,-1,0)),(1,(0,-1,0,0,0,-1)),(562,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(1,(0,-1,0,1,0,0)),(1,(0,-1,1,0,0,0)),(-14,(0,0,-1,0,0,0)),(-11,(0,0,0,-1,0,0)),(-14,(0,0,0,0,0,-1)),(-3391,(0,0,0,0,0,0)),(-14,(0,0,0,0,0,1)),(-11,(0,0,0,1,0,0)),(-14,(0,0,1,0,0,0)),(14,(1,-1,0,0,-1,0)),(-14,(1,0,0,0,-1,0))]
def typedRowShape32_729 : LPoly := [(1,(-1,-1,0,-1,0,0)),(73,(-1,-1,0,0,0,0)),(-73,(-1,0,0,0,1,0)),(-1,(-1,0,0,1,1,0)),(10,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,-1,0)),(8,(0,-1,0,-1,0,0)),(-11,(0,-1,0,0,-1,0)),(10,(0,-1,0,0,0,-1)),(1216,(0,-1,0,0,0,0)),(10,(0,-1,0,0,0,1)),(8,(0,-1,0,1,0,0)),(10,(0,-1,1,0,0,0)),(-74,(0,0,-1,0,0,0)),(-1,(0,0,-1,0,0,1)),(-1,(0,0,-1,1,0,0)),(-1,(0,0,0,-1,0,-1)),(-46,(0,0,0,-1,0,0)),(-74,(0,0,0,0,0,-1)),(-6150,(0,0,0,0,0,0))]
def typedRowShape32_730 : LPoly := [(-74,(0,0,0,0,0,1)),(-46,(0,0,0,1,0,0)),(-1,(0,0,0,1,0,1)),(-1,(0,0,1,-1,0,0)),(-1,(0,0,1,0,0,-1)),(-74,(0,0,1,0,0,0)),(1,(1,-1,0,-1,-1,0)),(73,(1,-1,0,0,-1,0)),(-1,(1,0,0,-1,-1,0)),(-73,(1,0,0,0,-1,0))]
def typedRowShape32_731 : LPoly := (typedRowShape32_729++typedRowShape32_730)
def typedRowShape32_732 : LPoly := [(1,(-1,-1,-1,0,0,0)),(7,(-1,-1,0,-1,0,0)),(1,(-1,-1,0,0,0,-1)),(178,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,0,1)),(1,(-1,-1,1,0,0,0)),(-1,(-1,0,-1,0,1,0)),(-1,(-1,0,0,0,1,-1)),(-178,(-1,0,0,0,1,0)),(-1,(-1,0,0,0,1,1)),(-7,(-1,0,0,1,1,0)),(-1,(-1,0,1,0,1,0)),(35,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1)),(1,(0,-1,-1,1,0,0)),(7,(0,-1,0,-1,-1,0)),(1,(0,-1,0,-1,0,-1)),(23,(0,-1,0,-1,0,0)),(-41,(0,-1,0,0,-1,0)),(35,(0,-1,0,0,0,-1))]
def typedRowShape32_733 : LPoly := [(1462,(0,-1,0,0,0,0)),(35,(0,-1,0,0,0,1)),(23,(0,-1,0,1,0,0)),(1,(0,-1,0,1,0,1)),(1,(0,-1,1,-1,0,0)),(1,(0,-1,1,0,0,-1)),(35,(0,-1,1,0,0,0)),(-186,(0,0,-1,0,0,0)),(-10,(0,0,-1,0,0,1)),(-7,(0,0,-1,1,0,0)),(1,(0,0,-1,1,0,1)),(-7,(0,0,0,-1,0,-1)),(-92,(0,0,0,-1,0,0)),(-186,(0,0,0,0,0,-1)),(-6583,(0,0,0,0,0,0)),(-186,(0,0,0,0,0,1)),(-92,(0,0,0,1,0,0)),(-7,(0,0,0,1,0,1)),(1,(0,0,1,-1,0,-1)),(-7,(0,0,1,-1,0,0))]
def typedRowShape32_734 : LPoly := [(-10,(0,0,1,0,0,-1)),(-186,(0,0,1,0,0,0)),(1,(1,-1,-1,0,-1,0)),(7,(1,-1,0,-1,-1,0)),(1,(1,-1,0,0,-1,-1)),(178,(1,-1,0,0,-1,0)),(1,(1,-1,0,0,-1,1)),(1,(1,-1,1,0,-1,0)),(-1,(1,0,-1,0,-1,0)),(-7,(1,0,0,-1,-1,0)),(-1,(1,0,0,0,-1,-1)),(-178,(1,0,0,0,-1,0)),(-1,(1,0,0,0,-1,1)),(-1,(1,0,1,0,-1,0))]
def typedRowShape32_735 : LPoly := (typedRowShape32_732++(typedRowShape32_733++typedRowShape32_734))
def typedRowShape32_736 : LPoly := [(6,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,-1,0,-1)),(16,(-1,-1,0,-1,0,0)),(5,(-1,-1,0,0,0,-1)),(206,(-1,-1,0,0,0,0)),(5,(-1,-1,0,0,0,1)),(1,(-1,-1,1,-1,0,0)),(6,(-1,-1,1,0,0,0)),(-5,(-1,0,-1,0,1,0)),(-1,(-1,0,-1,1,1,0)),(-6,(-1,0,0,0,1,-1)),(-206,(-1,0,0,0,1,0)),(-6,(-1,0,0,0,1,1)),(-16,(-1,0,0,1,1,0)),(-1,(-1,0,0,1,1,1)),(-5,(-1,0,1,0,1,0)),(-1,(0,-1,-1,0,-1,0)),(52,(0,-1,-1,0,0,0)),(6,(0,-1,-1,0,0,1)),(4,(0,-1,-1,1,0,0))]
def typedRowShape32_737 : LPoly := [(-1,(0,-1,-1,1,0,1)),(1,(0,-1,0,-1,-1,-1)),(16,(0,-1,0,-1,-1,0)),(4,(0,-1,0,-1,0,-1)),(30,(0,-1,0,-1,0,0)),(-1,(0,-1,0,0,-1,-1)),(-61,(0,-1,0,0,-1,0)),(-1,(0,-1,0,0,-1,1)),(52,(0,-1,0,0,0,-1)),(926,(0,-1,0,0,0,0)),(52,(0,-1,0,0,0,1)),(30,(0,-1,0,1,0,0)),(4,(0,-1,0,1,0,1)),(1,(0,-1,1,-1,-1,0)),(-1,(0,-1,1,-1,0,-1)),(4,(0,-1,1,-1,0,0)),(-1,(0,-1,1,0,-1,0)),(6,(0,-1,1,0,0,-1)),(52,(0,-1,1,0,0,0)),(-228,(0,0,-1,0,0,0))]
def typedRowShape32_738 : LPoly := [(-33,(0,0,-1,0,0,1)),(-16,(0,0,-1,1,0,0)),(5,(0,0,-1,1,0,1)),(-16,(0,0,0,-1,0,-1)),(-92,(0,0,0,-1,0,0)),(-229,(0,0,0,0,0,-1)),(-3915,(0,0,0,0,0,0)),(-229,(0,0,0,0,0,1)),(-92,(0,0,0,1,0,0)),(-16,(0,0,0,1,0,1)),(5,(0,0,1,-1,0,-1)),(-16,(0,0,1,-1,0,0)),(-33,(0,0,1,0,0,-1)),(-228,(0,0,1,0,0,0)),(5,(1,-1,-1,0,-1,0)),(1,(1,-1,0,-1,-1,-1)),(16,(1,-1,0,-1,-1,0)),(6,(1,-1,0,0,-1,-1)),(206,(1,-1,0,0,-1,0)),(6,(1,-1,0,0,-1,1))]
def typedRowShape32_739 : LPoly := [(1,(1,-1,1,-1,-1,0)),(5,(1,-1,1,0,-1,0)),(-5,(1,0,-1,0,-1,0)),(-1,(1,0,0,-1,-1,-1)),(-16,(1,0,0,-1,-1,0)),(-6,(1,0,0,0,-1,-1)),(-206,(1,0,0,0,-1,0)),(-6,(1,0,0,0,-1,1)),(-1,(1,0,1,-1,-1,0)),(-5,(1,0,1,0,-1,0))]
def typedRowShape32_740 : LPoly := ((typedRowShape32_736++typedRowShape32_737)++(typedRowShape32_738++typedRowShape32_739))
def typedRowShape32_741 : LPoly := [(10,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,0,0,1)),(3,(-1,-1,0,-1,0,-1)),(14,(-1,-1,0,-1,0,0)),(7,(-1,-1,0,0,0,-1)),(99,(-1,-1,0,0,0,0)),(7,(-1,-1,0,0,0,1)),(-1,(-1,-1,1,-1,0,-1)),(3,(-1,-1,1,-1,0,0)),(1,(-1,-1,1,0,0,-1)),(10,(-1,-1,1,0,0,0)),(-7,(-1,0,-1,0,1,0)),(-1,(-1,0,-1,0,1,1)),(-3,(-1,0,-1,1,1,0)),(1,(-1,0,-1,1,1,1)),(-10,(-1,0,0,0,1,-1)),(-99,(-1,0,0,0,1,0)),(-10,(-1,0,0,0,1,1)),(-14,(-1,0,0,1,1,0)),(-3,(-1,0,0,1,1,1))]
def typedRowShape32_742 : LPoly := [(-1,(-1,0,1,0,1,-1)),(-7,(-1,0,1,0,1,0)),(-3,(0,-1,-1,0,-1,0)),(31,(0,-1,-1,0,0,0)),(10,(0,-1,-1,0,0,1)),(5,(0,-1,-1,1,0,0)),(-2,(0,-1,-1,1,0,1)),(3,(0,-1,0,-1,-1,-1)),(14,(0,-1,0,-1,-1,0)),(5,(0,-1,0,-1,0,-1)),(18,(0,-1,0,-1,0,0)),(-3,(0,-1,0,0,-1,-1)),(-31,(0,-1,0,0,-1,0)),(-3,(0,-1,0,0,-1,1)),(31,(0,-1,0,0,0,-1)),(272,(0,-1,0,0,0,0)),(31,(0,-1,0,0,0,1)),(18,(0,-1,0,1,0,0)),(5,(0,-1,0,1,0,1)),(-1,(0,-1,1,-1,-1,-1))]
def typedRowShape32_743 : LPoly := [(3,(0,-1,1,-1,-1,0)),(-2,(0,-1,1,-1,0,-1)),(5,(0,-1,1,-1,0,0)),(-3,(0,-1,1,0,-1,0)),(10,(0,-1,1,0,0,-1)),(31,(0,-1,1,0,0,0)),(-124,(0,0,-1,0,0,0)),(-41,(0,0,-1,0,0,1)),(-14,(0,0,-1,1,0,0)),(6,(0,0,-1,1,0,1)),(-14,(0,0,0,-1,0,-1)),(-44,(0,0,0,-1,0,0)),(-127,(0,0,0,0,0,-1)),(-1138,(0,0,0,0,0,0)),(-127,(0,0,0,0,0,1)),(-44,(0,0,0,1,0,0)),(-14,(0,0,0,1,0,1)),(6,(0,0,1,-1,0,-1)),(-14,(0,0,1,-1,0,0)),(-41,(0,0,1,0,0,-1))]
def typedRowShape32_744 : LPoly := [(-124,(0,0,1,0,0,0)),(7,(1,-1,-1,0,-1,0)),(1,(1,-1,-1,0,-1,1)),(3,(1,-1,0,-1,-1,-1)),(14,(1,-1,0,-1,-1,0)),(10,(1,-1,0,0,-1,-1)),(99,(1,-1,0,0,-1,0)),(10,(1,-1,0,0,-1,1)),(-1,(1,-1,1,-1,-1,-1)),(3,(1,-1,1,-1,-1,0)),(1,(1,-1,1,0,-1,-1)),(7,(1,-1,1,0,-1,0)),(-7,(1,0,-1,0,-1,0)),(-1,(1,0,-1,0,-1,1)),(-3,(1,0,0,-1,-1,-1)),(-14,(1,0,0,-1,-1,0)),(-10,(1,0,0,0,-1,-1)),(-99,(1,0,0,0,-1,0)),(-10,(1,0,0,0,-1,1)),(1,(1,0,1,-1,-1,-1))]
def typedRowShape32_745 : LPoly := [(-3,(1,0,1,-1,-1,0)),(-1,(1,0,1,0,-1,-1)),(-7,(1,0,1,0,-1,0))]
def typedRowShape32_746 : LPoly := ((typedRowShape32_741++typedRowShape32_742)++(typedRowShape32_743++(typedRowShape32_744++typedRowShape32_745)))
def typedRowShape32_747 : LPoly := [(4,(-1,-1,-1,0,0,0)),(2,(-1,-1,-1,0,0,1)),(2,(-1,-1,0,-1,0,-1)),(4,(-1,-1,0,-1,0,0)),(2,(-1,-1,0,0,0,-1)),(13,(-1,-1,0,0,0,0)),(2,(-1,-1,0,0,0,1)),(-1,(-1,-1,1,-1,0,-1)),(2,(-1,-1,1,-1,0,0)),(2,(-1,-1,1,0,0,-1)),(4,(-1,-1,1,0,0,0)),(-2,(-1,0,-1,0,1,0)),(-2,(-1,0,-1,0,1,1)),(-2,(-1,0,-1,1,1,0)),(1,(-1,0,-1,1,1,1)),(-4,(-1,0,0,0,1,-1)),(-13,(-1,0,0,0,1,0)),(-4,(-1,0,0,0,1,1)),(-4,(-1,0,0,1,1,0)),(-2,(-1,0,0,1,1,1))]
def typedRowShape32_748 : LPoly := [(-2,(-1,0,1,0,1,-1)),(-2,(-1,0,1,0,1,0)),(-1,(0,-1,-1,0,-1,0)),(-1,(0,-1,-1,0,-1,1)),(6,(0,-1,-1,0,0,0)),(4,(0,-1,-1,0,0,1)),(2,(0,-1,-1,1,0,0)),(-1,(0,-1,-1,1,0,1)),(2,(0,-1,0,-1,-1,-1)),(4,(0,-1,0,-1,-1,0)),(2,(0,-1,0,-1,0,-1)),(4,(0,-1,0,-1,0,0)),(-1,(0,-1,0,0,-1,-1)),(-3,(0,-1,0,0,-1,0)),(-1,(0,-1,0,0,-1,1)),(6,(0,-1,0,0,0,-1)),(26,(0,-1,0,0,0,0)),(6,(0,-1,0,0,0,1)),(4,(0,-1,0,1,0,0)),(2,(0,-1,0,1,0,1))]
def typedRowShape32_749 : LPoly := [(-1,(0,-1,1,-1,-1,-1)),(2,(0,-1,1,-1,-1,0)),(-1,(0,-1,1,-1,0,-1)),(2,(0,-1,1,-1,0,0)),(-1,(0,-1,1,0,-1,-1)),(-1,(0,-1,1,0,-1,0)),(4,(0,-1,1,0,0,-1)),(6,(0,-1,1,0,0,0)),(-23,(0,0,-1,0,0,0)),(-15,(0,0,-1,0,0,1)),(-4,(0,0,-1,1,0,0)),(2,(0,0,-1,1,0,1)),(-4,(0,0,0,-1,0,-1)),(-8,(0,0,0,-1,0,0)),(-25,(0,0,0,0,0,-1)),(-116,(0,0,0,0,0,0)),(-25,(0,0,0,0,0,1)),(-8,(0,0,0,1,0,0)),(-4,(0,0,0,1,0,1)),(2,(0,0,1,-1,0,-1))]
def typedRowShape32_750 : LPoly := [(-4,(0,0,1,-1,0,0)),(-15,(0,0,1,0,0,-1)),(-23,(0,0,1,0,0,0)),(2,(1,-1,-1,0,-1,0)),(2,(1,-1,-1,0,-1,1)),(2,(1,-1,0,-1,-1,-1)),(4,(1,-1,0,-1,-1,0)),(4,(1,-1,0,0,-1,-1)),(13,(1,-1,0,0,-1,0)),(4,(1,-1,0,0,-1,1)),(-1,(1,-1,1,-1,-1,-1)),(2,(1,-1,1,-1,-1,0)),(2,(1,-1,1,0,-1,-1)),(2,(1,-1,1,0,-1,0)),(-2,(1,0,-1,0,-1,0)),(-2,(1,0,-1,0,-1,1)),(-2,(1,0,0,-1,-1,-1)),(-4,(1,0,0,-1,-1,0)),(-4,(1,0,0,0,-1,-1)),(-13,(1,0,0,0,-1,0))]
def typedRowShape32_751 : LPoly := [(-4,(1,0,0,0,-1,1)),(1,(1,0,1,-1,-1,-1)),(-2,(1,0,1,-1,-1,0)),(-2,(1,0,1,0,-1,-1)),(-2,(1,0,1,0,-1,0))]
def typedRowShape32_752 : LPoly := ((typedRowShape32_747++typedRowShape32_748)++(typedRowShape32_749++(typedRowShape32_750++typedRowShape32_751)))
def SixDet32RootTerm1Val : UPoly := [(2,typedRowShape32_724),(3,typedRowShape32_725),(4,typedRowShape32_726),(5,typedRowShape32_727),(6,typedRowShape32_728),(7,typedRowShape32_731),(8,typedRowShape32_735),(9,typedRowShape32_740),(10,typedRowShape32_746),(11,typedRowShape32_752)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32RootTerm1Eq : negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) SixDet32S1_0_2_3_4_5_6_7_8_9_10Val) = SixDet32RootTerm1Val := by decide +kernel

def typedRowShape32_753 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRowShape32_754 : LPoly := [(-23,(0,0,0,0,0,0)),(1,(0,1,0,0,0,0))]
def typedRowShape32_755 : LPoly := [(-219,(0,0,0,0,0,0)),(19,(0,1,0,0,0,0))]
def typedRowShape32_756 : LPoly := [(-1,(-1,0,0,0,0,0)),(1,(-1,1,0,0,1,0)),(-1,(0,0,-1,0,0,0)),(-1,(0,0,0,-1,0,0)),(-1,(0,0,0,0,0,-1)),(-1124,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(-1,(0,0,0,1,0,0)),(-1,(0,0,1,0,0,0)),(144,(0,1,0,0,0,0)),(-1,(1,0,0,0,0,0)),(1,(1,1,0,0,0,0))]
def typedRowShape32_757 : LPoly := [(-14,(-1,0,0,0,0,0)),(14,(-1,1,0,0,1,0)),(-14,(0,0,-1,0,0,0)),(-11,(0,0,0,-1,0,0)),(-14,(0,0,0,0,0,-1)),(-3391,(0,0,0,0,0,0)),(-14,(0,0,0,0,0,1)),(-11,(0,0,0,1,0,0)),(-14,(0,0,1,0,0,0)),(1,(0,1,-1,0,0,0)),(1,(0,1,0,-1,0,0)),(1,(0,1,0,0,0,-1)),(562,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(-1,(0,1,0,0,1,0)),(1,(0,1,0,1,0,0)),(1,(0,1,1,0,0,0)),(-14,(1,0,0,0,0,0)),(14,(1,1,0,0,0,0))]
def typedRowShape32_758 : LPoly := [(-1,(-1,0,0,-1,0,0)),(-73,(-1,0,0,0,0,0)),(73,(-1,1,0,0,1,0)),(1,(-1,1,0,1,1,0)),(-74,(0,0,-1,0,0,0)),(-1,(0,0,-1,0,0,1)),(-1,(0,0,-1,1,0,0)),(-1,(0,0,0,-1,0,-1)),(-46,(0,0,0,-1,0,0)),(-74,(0,0,0,0,0,-1)),(-6150,(0,0,0,0,0,0)),(-74,(0,0,0,0,0,1)),(-46,(0,0,0,1,0,0)),(-1,(0,0,0,1,0,1)),(-1,(0,0,1,-1,0,0)),(-1,(0,0,1,0,0,-1)),(-74,(0,0,1,0,0,0)),(10,(0,1,-1,0,0,0)),(8,(0,1,0,-1,0,0)),(10,(0,1,0,0,0,-1))]
def typedRowShape32_759 : LPoly := [(1216,(0,1,0,0,0,0)),(10,(0,1,0,0,0,1)),(-11,(0,1,0,0,1,0)),(8,(0,1,0,1,0,0)),(1,(0,1,0,1,1,0)),(10,(0,1,1,0,0,0)),(-73,(1,0,0,0,0,0)),(-1,(1,0,0,1,0,0)),(73,(1,1,0,0,0,0)),(1,(1,1,0,1,0,0))]
def typedRowShape32_760 : LPoly := (typedRowShape32_758++typedRowShape32_759)
def typedRowShape32_761 : LPoly := [(-1,(-1,0,-1,0,0,0)),(-7,(-1,0,0,-1,0,0)),(-1,(-1,0,0,0,0,-1)),(-178,(-1,0,0,0,0,0)),(-1,(-1,0,0,0,0,1)),(-1,(-1,0,1,0,0,0)),(1,(-1,1,-1,0,1,0)),(1,(-1,1,0,0,1,-1)),(178,(-1,1,0,0,1,0)),(1,(-1,1,0,0,1,1)),(7,(-1,1,0,1,1,0)),(1,(-1,1,1,0,1,0)),(-186,(0,0,-1,0,0,0)),(-10,(0,0,-1,0,0,1)),(-7,(0,0,-1,1,0,0)),(1,(0,0,-1,1,0,1)),(-7,(0,0,0,-1,0,-1)),(-92,(0,0,0,-1,0,0)),(-186,(0,0,0,0,0,-1)),(-6583,(0,0,0,0,0,0))]
def typedRowShape32_762 : LPoly := [(-186,(0,0,0,0,0,1)),(-92,(0,0,0,1,0,0)),(-7,(0,0,0,1,0,1)),(1,(0,0,1,-1,0,-1)),(-7,(0,0,1,-1,0,0)),(-10,(0,0,1,0,0,-1)),(-186,(0,0,1,0,0,0)),(35,(0,1,-1,0,0,0)),(1,(0,1,-1,0,0,1)),(1,(0,1,-1,1,0,0)),(1,(0,1,0,-1,0,-1)),(23,(0,1,0,-1,0,0)),(35,(0,1,0,0,0,-1)),(1462,(0,1,0,0,0,0)),(35,(0,1,0,0,0,1)),(-41,(0,1,0,0,1,0)),(23,(0,1,0,1,0,0)),(1,(0,1,0,1,0,1)),(7,(0,1,0,1,1,0)),(1,(0,1,1,-1,0,0))]
def typedRowShape32_763 : LPoly := [(1,(0,1,1,0,0,-1)),(35,(0,1,1,0,0,0)),(-1,(1,0,-1,0,0,0)),(-1,(1,0,0,0,0,-1)),(-178,(1,0,0,0,0,0)),(-1,(1,0,0,0,0,1)),(-7,(1,0,0,1,0,0)),(-1,(1,0,1,0,0,0)),(1,(1,1,-1,0,0,0)),(1,(1,1,0,0,0,-1)),(178,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(7,(1,1,0,1,0,0)),(1,(1,1,1,0,0,0))]
def typedRowShape32_764 : LPoly := (typedRowShape32_761++(typedRowShape32_762++typedRowShape32_763))
def typedRowShape32_765 : LPoly := [(-6,(-1,0,-1,0,0,0)),(-1,(-1,0,0,-1,0,-1)),(-16,(-1,0,0,-1,0,0)),(-5,(-1,0,0,0,0,-1)),(-206,(-1,0,0,0,0,0)),(-5,(-1,0,0,0,0,1)),(-1,(-1,0,1,-1,0,0)),(-6,(-1,0,1,0,0,0)),(5,(-1,1,-1,0,1,0)),(1,(-1,1,-1,1,1,0)),(6,(-1,1,0,0,1,-1)),(206,(-1,1,0,0,1,0)),(6,(-1,1,0,0,1,1)),(16,(-1,1,0,1,1,0)),(1,(-1,1,0,1,1,1)),(5,(-1,1,1,0,1,0)),(-229,(0,0,-1,0,0,0)),(-33,(0,0,-1,0,0,1)),(-16,(0,0,-1,1,0,0)),(5,(0,0,-1,1,0,1))]
def typedRowShape32_766 : LPoly := [(-16,(0,0,0,-1,0,-1)),(-92,(0,0,0,-1,0,0)),(-228,(0,0,0,0,0,-1)),(-3915,(0,0,0,0,0,0)),(-228,(0,0,0,0,0,1)),(-92,(0,0,0,1,0,0)),(-16,(0,0,0,1,0,1)),(5,(0,0,1,-1,0,-1)),(-16,(0,0,1,-1,0,0)),(-33,(0,0,1,0,0,-1)),(-229,(0,0,1,0,0,0)),(52,(0,1,-1,0,0,0)),(6,(0,1,-1,0,0,1)),(-1,(0,1,-1,0,1,0)),(4,(0,1,-1,1,0,0)),(-1,(0,1,-1,1,0,1)),(1,(0,1,-1,1,1,0)),(4,(0,1,0,-1,0,-1)),(30,(0,1,0,-1,0,0)),(52,(0,1,0,0,0,-1))]
def typedRowShape32_767 : LPoly := [(926,(0,1,0,0,0,0)),(52,(0,1,0,0,0,1)),(-1,(0,1,0,0,1,-1)),(-61,(0,1,0,0,1,0)),(-1,(0,1,0,0,1,1)),(30,(0,1,0,1,0,0)),(4,(0,1,0,1,0,1)),(16,(0,1,0,1,1,0)),(1,(0,1,0,1,1,1)),(-1,(0,1,1,-1,0,-1)),(4,(0,1,1,-1,0,0)),(6,(0,1,1,0,0,-1)),(52,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0)),(-6,(1,0,-1,0,0,0)),(-1,(1,0,-1,1,0,0)),(-5,(1,0,0,0,0,-1)),(-206,(1,0,0,0,0,0)),(-5,(1,0,0,0,0,1)),(-16,(1,0,0,1,0,0))]
def typedRowShape32_768 : LPoly := [(-1,(1,0,0,1,0,1)),(-6,(1,0,1,0,0,0)),(6,(1,1,-1,0,0,0)),(1,(1,1,-1,1,0,0)),(5,(1,1,0,0,0,-1)),(206,(1,1,0,0,0,0)),(5,(1,1,0,0,0,1)),(16,(1,1,0,1,0,0)),(1,(1,1,0,1,0,1)),(6,(1,1,1,0,0,0))]
def typedRowShape32_769 : LPoly := ((typedRowShape32_765++typedRowShape32_766)++(typedRowShape32_767++typedRowShape32_768))
def typedRowShape32_770 : LPoly := [(-10,(-1,0,-1,0,0,0)),(-1,(-1,0,-1,0,0,1)),(-3,(-1,0,0,-1,0,-1)),(-14,(-1,0,0,-1,0,0)),(-7,(-1,0,0,0,0,-1)),(-99,(-1,0,0,0,0,0)),(-7,(-1,0,0,0,0,1)),(1,(-1,0,1,-1,0,-1)),(-3,(-1,0,1,-1,0,0)),(-1,(-1,0,1,0,0,-1)),(-10,(-1,0,1,0,0,0)),(7,(-1,1,-1,0,1,0)),(1,(-1,1,-1,0,1,1)),(3,(-1,1,-1,1,1,0)),(-1,(-1,1,-1,1,1,1)),(10,(-1,1,0,0,1,-1)),(99,(-1,1,0,0,1,0)),(10,(-1,1,0,0,1,1)),(14,(-1,1,0,1,1,0)),(3,(-1,1,0,1,1,1))]
def typedRowShape32_771 : LPoly := [(1,(-1,1,1,0,1,-1)),(7,(-1,1,1,0,1,0)),(-127,(0,0,-1,0,0,0)),(-41,(0,0,-1,0,0,1)),(-14,(0,0,-1,1,0,0)),(6,(0,0,-1,1,0,1)),(-14,(0,0,0,-1,0,-1)),(-44,(0,0,0,-1,0,0)),(-124,(0,0,0,0,0,-1)),(-1138,(0,0,0,0,0,0)),(-124,(0,0,0,0,0,1)),(-44,(0,0,0,1,0,0)),(-14,(0,0,0,1,0,1)),(6,(0,0,1,-1,0,-1)),(-14,(0,0,1,-1,0,0)),(-41,(0,0,1,0,0,-1)),(-127,(0,0,1,0,0,0)),(31,(0,1,-1,0,0,0)),(10,(0,1,-1,0,0,1)),(-3,(0,1,-1,0,1,0))]
def typedRowShape32_772 : LPoly := [(5,(0,1,-1,1,0,0)),(-2,(0,1,-1,1,0,1)),(3,(0,1,-1,1,1,0)),(-1,(0,1,-1,1,1,1)),(5,(0,1,0,-1,0,-1)),(18,(0,1,0,-1,0,0)),(31,(0,1,0,0,0,-1)),(272,(0,1,0,0,0,0)),(31,(0,1,0,0,0,1)),(-3,(0,1,0,0,1,-1)),(-31,(0,1,0,0,1,0)),(-3,(0,1,0,0,1,1)),(18,(0,1,0,1,0,0)),(5,(0,1,0,1,0,1)),(14,(0,1,0,1,1,0)),(3,(0,1,0,1,1,1)),(-2,(0,1,1,-1,0,-1)),(5,(0,1,1,-1,0,0)),(10,(0,1,1,0,0,-1)),(31,(0,1,1,0,0,0))]
def typedRowShape32_773 : LPoly := [(-3,(0,1,1,0,1,0)),(-10,(1,0,-1,0,0,0)),(-1,(1,0,-1,0,0,1)),(-3,(1,0,-1,1,0,0)),(1,(1,0,-1,1,0,1)),(-7,(1,0,0,0,0,-1)),(-99,(1,0,0,0,0,0)),(-7,(1,0,0,0,0,1)),(-14,(1,0,0,1,0,0)),(-3,(1,0,0,1,0,1)),(-1,(1,0,1,0,0,-1)),(-10,(1,0,1,0,0,0)),(10,(1,1,-1,0,0,0)),(1,(1,1,-1,0,0,1)),(3,(1,1,-1,1,0,0)),(-1,(1,1,-1,1,0,1)),(7,(1,1,0,0,0,-1)),(99,(1,1,0,0,0,0)),(7,(1,1,0,0,0,1)),(14,(1,1,0,1,0,0))]
def typedRowShape32_774 : LPoly := [(3,(1,1,0,1,0,1)),(1,(1,1,1,0,0,-1)),(10,(1,1,1,0,0,0))]
def typedRowShape32_775 : LPoly := ((typedRowShape32_770++typedRowShape32_771)++(typedRowShape32_772++(typedRowShape32_773++typedRowShape32_774)))
def typedRowShape32_776 : LPoly := [(-4,(-1,0,-1,0,0,0)),(-2,(-1,0,-1,0,0,1)),(-2,(-1,0,0,-1,0,-1)),(-4,(-1,0,0,-1,0,0)),(-2,(-1,0,0,0,0,-1)),(-13,(-1,0,0,0,0,0)),(-2,(-1,0,0,0,0,1)),(1,(-1,0,1,-1,0,-1)),(-2,(-1,0,1,-1,0,0)),(-2,(-1,0,1,0,0,-1)),(-4,(-1,0,1,0,0,0)),(2,(-1,1,-1,0,1,0)),(2,(-1,1,-1,0,1,1)),(2,(-1,1,-1,1,1,0)),(-1,(-1,1,-1,1,1,1)),(4,(-1,1,0,0,1,-1)),(13,(-1,1,0,0,1,0)),(4,(-1,1,0,0,1,1)),(4,(-1,1,0,1,1,0)),(2,(-1,1,0,1,1,1))]
def typedRowShape32_777 : LPoly := [(2,(-1,1,1,0,1,-1)),(2,(-1,1,1,0,1,0)),(-25,(0,0,-1,0,0,0)),(-15,(0,0,-1,0,0,1)),(-4,(0,0,-1,1,0,0)),(2,(0,0,-1,1,0,1)),(-4,(0,0,0,-1,0,-1)),(-8,(0,0,0,-1,0,0)),(-23,(0,0,0,0,0,-1)),(-116,(0,0,0,0,0,0)),(-23,(0,0,0,0,0,1)),(-8,(0,0,0,1,0,0)),(-4,(0,0,0,1,0,1)),(2,(0,0,1,-1,0,-1)),(-4,(0,0,1,-1,0,0)),(-15,(0,0,1,0,0,-1)),(-25,(0,0,1,0,0,0)),(6,(0,1,-1,0,0,0)),(4,(0,1,-1,0,0,1)),(-1,(0,1,-1,0,1,0))]
def typedRowShape32_778 : LPoly := [(-1,(0,1,-1,0,1,1)),(2,(0,1,-1,1,0,0)),(-1,(0,1,-1,1,0,1)),(2,(0,1,-1,1,1,0)),(-1,(0,1,-1,1,1,1)),(2,(0,1,0,-1,0,-1)),(4,(0,1,0,-1,0,0)),(6,(0,1,0,0,0,-1)),(26,(0,1,0,0,0,0)),(6,(0,1,0,0,0,1)),(-1,(0,1,0,0,1,-1)),(-3,(0,1,0,0,1,0)),(-1,(0,1,0,0,1,1)),(4,(0,1,0,1,0,0)),(2,(0,1,0,1,0,1)),(4,(0,1,0,1,1,0)),(2,(0,1,0,1,1,1)),(-1,(0,1,1,-1,0,-1)),(2,(0,1,1,-1,0,0)),(4,(0,1,1,0,0,-1))]
def typedRowShape32_779 : LPoly := [(6,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,-1)),(-1,(0,1,1,0,1,0)),(-4,(1,0,-1,0,0,0)),(-2,(1,0,-1,0,0,1)),(-2,(1,0,-1,1,0,0)),(1,(1,0,-1,1,0,1)),(-2,(1,0,0,0,0,-1)),(-13,(1,0,0,0,0,0)),(-2,(1,0,0,0,0,1)),(-4,(1,0,0,1,0,0)),(-2,(1,0,0,1,0,1)),(-2,(1,0,1,0,0,-1)),(-4,(1,0,1,0,0,0)),(4,(1,1,-1,0,0,0)),(2,(1,1,-1,0,0,1)),(2,(1,1,-1,1,0,0)),(-1,(1,1,-1,1,0,1)),(2,(1,1,0,0,0,-1)),(13,(1,1,0,0,0,0))]
def typedRowShape32_780 : LPoly := [(2,(1,1,0,0,0,1)),(4,(1,1,0,1,0,0)),(2,(1,1,0,1,0,1)),(2,(1,1,1,0,0,-1)),(4,(1,1,1,0,0,0))]
def typedRowShape32_781 : LPoly := ((typedRowShape32_776++typedRowShape32_777)++(typedRowShape32_778++(typedRowShape32_779++typedRowShape32_780)))
def SixDet32RootTerm2Val : UPoly := [(2,typedRowShape32_753),(3,typedRowShape32_754),(4,typedRowShape32_755),(5,typedRowShape32_756),(6,typedRowShape32_757),(7,typedRowShape32_760),(8,typedRowShape32_764),(9,typedRowShape32_769),(10,typedRowShape32_775),(11,typedRowShape32_781)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32RootTerm2Eq : negUP (mulEntry (Entry.off (0, 1, 0, 0, 0, 0)) SixDet32S1_0_1_2_4_5_6_7_8_9_10Val) = SixDet32RootTerm2Val := by decide +kernel

def typedRowShape32_782 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRowShape32_783 : LPoly := [(-23,(0,0,0,0,0,0)),(1,(0,1,0,0,0,0))]
def typedRowShape32_784 : LPoly := [(-219,(0,0,0,0,0,0)),(19,(0,1,0,0,0,0))]
def typedRowShape32_785 : LPoly := [(-1,(-1,0,0,0,0,0)),(1,(-1,1,0,0,1,0)),(-1,(0,0,-1,0,0,0)),(-1,(0,0,0,-1,0,0)),(-1,(0,0,0,0,0,-1)),(-1124,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(-1,(0,0,0,1,0,0)),(-1,(0,0,1,0,0,0)),(144,(0,1,0,0,0,0)),(-1,(1,0,0,0,0,0)),(1,(1,1,0,0,0,0))]
def typedRowShape32_786 : LPoly := [(-14,(-1,0,0,0,0,0)),(14,(-1,1,0,0,1,0)),(-14,(0,0,-1,0,0,0)),(-11,(0,0,0,-1,0,0)),(-14,(0,0,0,0,0,-1)),(-3391,(0,0,0,0,0,0)),(-14,(0,0,0,0,0,1)),(-11,(0,0,0,1,0,0)),(-14,(0,0,1,0,0,0)),(1,(0,1,-1,0,0,0)),(1,(0,1,0,-1,0,0)),(1,(0,1,0,0,0,-1)),(562,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(-1,(0,1,0,0,1,0)),(1,(0,1,0,1,0,0)),(1,(0,1,1,0,0,0)),(-14,(1,0,0,0,0,0)),(14,(1,1,0,0,0,0))]
def typedRowShape32_787 : LPoly := [(-1,(-1,0,0,-1,0,0)),(-73,(-1,0,0,0,0,0)),(73,(-1,1,0,0,1,0)),(1,(-1,1,0,1,1,0)),(-74,(0,0,-1,0,0,0)),(-1,(0,0,-1,0,0,1)),(-1,(0,0,-1,1,0,0)),(-1,(0,0,0,-1,0,-1)),(-46,(0,0,0,-1,0,0)),(-74,(0,0,0,0,0,-1)),(-6150,(0,0,0,0,0,0)),(-74,(0,0,0,0,0,1)),(-46,(0,0,0,1,0,0)),(-1,(0,0,0,1,0,1)),(-1,(0,0,1,-1,0,0)),(-1,(0,0,1,0,0,-1)),(-74,(0,0,1,0,0,0)),(10,(0,1,-1,0,0,0)),(8,(0,1,0,-1,0,0)),(10,(0,1,0,0,0,-1))]
def typedRowShape32_788 : LPoly := [(1216,(0,1,0,0,0,0)),(10,(0,1,0,0,0,1)),(-11,(0,1,0,0,1,0)),(8,(0,1,0,1,0,0)),(1,(0,1,0,1,1,0)),(10,(0,1,1,0,0,0)),(-73,(1,0,0,0,0,0)),(-1,(1,0,0,1,0,0)),(73,(1,1,0,0,0,0)),(1,(1,1,0,1,0,0))]
def typedRowShape32_789 : LPoly := (typedRowShape32_787++typedRowShape32_788)
def typedRowShape32_790 : LPoly := [(-1,(-1,0,-1,0,0,0)),(-7,(-1,0,0,-1,0,0)),(-1,(-1,0,0,0,0,-1)),(-178,(-1,0,0,0,0,0)),(-1,(-1,0,0,0,0,1)),(-1,(-1,0,1,0,0,0)),(1,(-1,1,-1,0,1,0)),(1,(-1,1,0,0,1,-1)),(178,(-1,1,0,0,1,0)),(1,(-1,1,0,0,1,1)),(7,(-1,1,0,1,1,0)),(1,(-1,1,1,0,1,0)),(-186,(0,0,-1,0,0,0)),(-10,(0,0,-1,0,0,1)),(-7,(0,0,-1,1,0,0)),(1,(0,0,-1,1,0,1)),(-7,(0,0,0,-1,0,-1)),(-92,(0,0,0,-1,0,0)),(-186,(0,0,0,0,0,-1)),(-6583,(0,0,0,0,0,0))]
def typedRowShape32_791 : LPoly := [(-186,(0,0,0,0,0,1)),(-92,(0,0,0,1,0,0)),(-7,(0,0,0,1,0,1)),(1,(0,0,1,-1,0,-1)),(-7,(0,0,1,-1,0,0)),(-10,(0,0,1,0,0,-1)),(-186,(0,0,1,0,0,0)),(35,(0,1,-1,0,0,0)),(1,(0,1,-1,0,0,1)),(1,(0,1,-1,1,0,0)),(1,(0,1,0,-1,0,-1)),(23,(0,1,0,-1,0,0)),(35,(0,1,0,0,0,-1)),(1462,(0,1,0,0,0,0)),(35,(0,1,0,0,0,1)),(-41,(0,1,0,0,1,0)),(23,(0,1,0,1,0,0)),(1,(0,1,0,1,0,1)),(7,(0,1,0,1,1,0)),(1,(0,1,1,-1,0,0))]
def typedRowShape32_792 : LPoly := [(1,(0,1,1,0,0,-1)),(35,(0,1,1,0,0,0)),(-1,(1,0,-1,0,0,0)),(-1,(1,0,0,0,0,-1)),(-178,(1,0,0,0,0,0)),(-1,(1,0,0,0,0,1)),(-7,(1,0,0,1,0,0)),(-1,(1,0,1,0,0,0)),(1,(1,1,-1,0,0,0)),(1,(1,1,0,0,0,-1)),(178,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(7,(1,1,0,1,0,0)),(1,(1,1,1,0,0,0))]
def typedRowShape32_793 : LPoly := (typedRowShape32_790++(typedRowShape32_791++typedRowShape32_792))
def typedRowShape32_794 : LPoly := [(-6,(-1,0,-1,0,0,0)),(-1,(-1,0,0,-1,0,-1)),(-16,(-1,0,0,-1,0,0)),(-5,(-1,0,0,0,0,-1)),(-206,(-1,0,0,0,0,0)),(-5,(-1,0,0,0,0,1)),(-1,(-1,0,1,-1,0,0)),(-6,(-1,0,1,0,0,0)),(5,(-1,1,-1,0,1,0)),(1,(-1,1,-1,1,1,0)),(6,(-1,1,0,0,1,-1)),(206,(-1,1,0,0,1,0)),(6,(-1,1,0,0,1,1)),(16,(-1,1,0,1,1,0)),(1,(-1,1,0,1,1,1)),(5,(-1,1,1,0,1,0)),(-229,(0,0,-1,0,0,0)),(-33,(0,0,-1,0,0,1)),(-16,(0,0,-1,1,0,0)),(5,(0,0,-1,1,0,1))]
def typedRowShape32_795 : LPoly := [(-16,(0,0,0,-1,0,-1)),(-92,(0,0,0,-1,0,0)),(-228,(0,0,0,0,0,-1)),(-3915,(0,0,0,0,0,0)),(-228,(0,0,0,0,0,1)),(-92,(0,0,0,1,0,0)),(-16,(0,0,0,1,0,1)),(5,(0,0,1,-1,0,-1)),(-16,(0,0,1,-1,0,0)),(-33,(0,0,1,0,0,-1)),(-229,(0,0,1,0,0,0)),(52,(0,1,-1,0,0,0)),(6,(0,1,-1,0,0,1)),(-1,(0,1,-1,0,1,0)),(4,(0,1,-1,1,0,0)),(-1,(0,1,-1,1,0,1)),(1,(0,1,-1,1,1,0)),(4,(0,1,0,-1,0,-1)),(30,(0,1,0,-1,0,0)),(52,(0,1,0,0,0,-1))]
def typedRowShape32_796 : LPoly := [(926,(0,1,0,0,0,0)),(52,(0,1,0,0,0,1)),(-1,(0,1,0,0,1,-1)),(-61,(0,1,0,0,1,0)),(-1,(0,1,0,0,1,1)),(30,(0,1,0,1,0,0)),(4,(0,1,0,1,0,1)),(16,(0,1,0,1,1,0)),(1,(0,1,0,1,1,1)),(-1,(0,1,1,-1,0,-1)),(4,(0,1,1,-1,0,0)),(6,(0,1,1,0,0,-1)),(52,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0)),(-6,(1,0,-1,0,0,0)),(-1,(1,0,-1,1,0,0)),(-5,(1,0,0,0,0,-1)),(-206,(1,0,0,0,0,0)),(-5,(1,0,0,0,0,1)),(-16,(1,0,0,1,0,0))]
def typedRowShape32_797 : LPoly := [(-1,(1,0,0,1,0,1)),(-6,(1,0,1,0,0,0)),(6,(1,1,-1,0,0,0)),(1,(1,1,-1,1,0,0)),(5,(1,1,0,0,0,-1)),(206,(1,1,0,0,0,0)),(5,(1,1,0,0,0,1)),(16,(1,1,0,1,0,0)),(1,(1,1,0,1,0,1)),(6,(1,1,1,0,0,0))]
def typedRowShape32_798 : LPoly := ((typedRowShape32_794++typedRowShape32_795)++(typedRowShape32_796++typedRowShape32_797))
def typedRowShape32_799 : LPoly := [(-10,(-1,0,-1,0,0,0)),(-1,(-1,0,-1,0,0,1)),(-3,(-1,0,0,-1,0,-1)),(-14,(-1,0,0,-1,0,0)),(-7,(-1,0,0,0,0,-1)),(-99,(-1,0,0,0,0,0)),(-7,(-1,0,0,0,0,1)),(1,(-1,0,1,-1,0,-1)),(-3,(-1,0,1,-1,0,0)),(-1,(-1,0,1,0,0,-1)),(-10,(-1,0,1,0,0,0)),(7,(-1,1,-1,0,1,0)),(1,(-1,1,-1,0,1,1)),(3,(-1,1,-1,1,1,0)),(-1,(-1,1,-1,1,1,1)),(10,(-1,1,0,0,1,-1)),(99,(-1,1,0,0,1,0)),(10,(-1,1,0,0,1,1)),(14,(-1,1,0,1,1,0)),(3,(-1,1,0,1,1,1))]
def typedRowShape32_800 : LPoly := [(1,(-1,1,1,0,1,-1)),(7,(-1,1,1,0,1,0)),(-127,(0,0,-1,0,0,0)),(-41,(0,0,-1,0,0,1)),(-14,(0,0,-1,1,0,0)),(6,(0,0,-1,1,0,1)),(-14,(0,0,0,-1,0,-1)),(-44,(0,0,0,-1,0,0)),(-124,(0,0,0,0,0,-1)),(-1138,(0,0,0,0,0,0)),(-124,(0,0,0,0,0,1)),(-44,(0,0,0,1,0,0)),(-14,(0,0,0,1,0,1)),(6,(0,0,1,-1,0,-1)),(-14,(0,0,1,-1,0,0)),(-41,(0,0,1,0,0,-1)),(-127,(0,0,1,0,0,0)),(31,(0,1,-1,0,0,0)),(10,(0,1,-1,0,0,1)),(-3,(0,1,-1,0,1,0))]
def typedRowShape32_801 : LPoly := [(5,(0,1,-1,1,0,0)),(-2,(0,1,-1,1,0,1)),(3,(0,1,-1,1,1,0)),(-1,(0,1,-1,1,1,1)),(5,(0,1,0,-1,0,-1)),(18,(0,1,0,-1,0,0)),(31,(0,1,0,0,0,-1)),(272,(0,1,0,0,0,0)),(31,(0,1,0,0,0,1)),(-3,(0,1,0,0,1,-1)),(-31,(0,1,0,0,1,0)),(-3,(0,1,0,0,1,1)),(18,(0,1,0,1,0,0)),(5,(0,1,0,1,0,1)),(14,(0,1,0,1,1,0)),(3,(0,1,0,1,1,1)),(-2,(0,1,1,-1,0,-1)),(5,(0,1,1,-1,0,0)),(10,(0,1,1,0,0,-1)),(31,(0,1,1,0,0,0))]
def typedRowShape32_802 : LPoly := [(-3,(0,1,1,0,1,0)),(-10,(1,0,-1,0,0,0)),(-1,(1,0,-1,0,0,1)),(-3,(1,0,-1,1,0,0)),(1,(1,0,-1,1,0,1)),(-7,(1,0,0,0,0,-1)),(-99,(1,0,0,0,0,0)),(-7,(1,0,0,0,0,1)),(-14,(1,0,0,1,0,0)),(-3,(1,0,0,1,0,1)),(-1,(1,0,1,0,0,-1)),(-10,(1,0,1,0,0,0)),(10,(1,1,-1,0,0,0)),(1,(1,1,-1,0,0,1)),(3,(1,1,-1,1,0,0)),(-1,(1,1,-1,1,0,1)),(7,(1,1,0,0,0,-1)),(99,(1,1,0,0,0,0)),(7,(1,1,0,0,0,1)),(14,(1,1,0,1,0,0))]
def typedRowShape32_803 : LPoly := [(3,(1,1,0,1,0,1)),(1,(1,1,1,0,0,-1)),(10,(1,1,1,0,0,0))]
def typedRowShape32_804 : LPoly := ((typedRowShape32_799++typedRowShape32_800)++(typedRowShape32_801++(typedRowShape32_802++typedRowShape32_803)))
def typedRowShape32_805 : LPoly := [(-4,(-1,0,-1,0,0,0)),(-2,(-1,0,-1,0,0,1)),(-2,(-1,0,0,-1,0,-1)),(-4,(-1,0,0,-1,0,0)),(-2,(-1,0,0,0,0,-1)),(-13,(-1,0,0,0,0,0)),(-2,(-1,0,0,0,0,1)),(1,(-1,0,1,-1,0,-1)),(-2,(-1,0,1,-1,0,0)),(-2,(-1,0,1,0,0,-1)),(-4,(-1,0,1,0,0,0)),(2,(-1,1,-1,0,1,0)),(2,(-1,1,-1,0,1,1)),(2,(-1,1,-1,1,1,0)),(-1,(-1,1,-1,1,1,1)),(4,(-1,1,0,0,1,-1)),(13,(-1,1,0,0,1,0)),(4,(-1,1,0,0,1,1)),(4,(-1,1,0,1,1,0)),(2,(-1,1,0,1,1,1))]
def typedRowShape32_806 : LPoly := [(2,(-1,1,1,0,1,-1)),(2,(-1,1,1,0,1,0)),(-25,(0,0,-1,0,0,0)),(-15,(0,0,-1,0,0,1)),(-4,(0,0,-1,1,0,0)),(2,(0,0,-1,1,0,1)),(-4,(0,0,0,-1,0,-1)),(-8,(0,0,0,-1,0,0)),(-23,(0,0,0,0,0,-1)),(-116,(0,0,0,0,0,0)),(-23,(0,0,0,0,0,1)),(-8,(0,0,0,1,0,0)),(-4,(0,0,0,1,0,1)),(2,(0,0,1,-1,0,-1)),(-4,(0,0,1,-1,0,0)),(-15,(0,0,1,0,0,-1)),(-25,(0,0,1,0,0,0)),(6,(0,1,-1,0,0,0)),(4,(0,1,-1,0,0,1)),(-1,(0,1,-1,0,1,0))]
def typedRowShape32_807 : LPoly := [(-1,(0,1,-1,0,1,1)),(2,(0,1,-1,1,0,0)),(-1,(0,1,-1,1,0,1)),(2,(0,1,-1,1,1,0)),(-1,(0,1,-1,1,1,1)),(2,(0,1,0,-1,0,-1)),(4,(0,1,0,-1,0,0)),(6,(0,1,0,0,0,-1)),(26,(0,1,0,0,0,0)),(6,(0,1,0,0,0,1)),(-1,(0,1,0,0,1,-1)),(-3,(0,1,0,0,1,0)),(-1,(0,1,0,0,1,1)),(4,(0,1,0,1,0,0)),(2,(0,1,0,1,0,1)),(4,(0,1,0,1,1,0)),(2,(0,1,0,1,1,1)),(-1,(0,1,1,-1,0,-1)),(2,(0,1,1,-1,0,0)),(4,(0,1,1,0,0,-1))]
def typedRowShape32_808 : LPoly := [(6,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,-1)),(-1,(0,1,1,0,1,0)),(-4,(1,0,-1,0,0,0)),(-2,(1,0,-1,0,0,1)),(-2,(1,0,-1,1,0,0)),(1,(1,0,-1,1,0,1)),(-2,(1,0,0,0,0,-1)),(-13,(1,0,0,0,0,0)),(-2,(1,0,0,0,0,1)),(-4,(1,0,0,1,0,0)),(-2,(1,0,0,1,0,1)),(-2,(1,0,1,0,0,-1)),(-4,(1,0,1,0,0,0)),(4,(1,1,-1,0,0,0)),(2,(1,1,-1,0,0,1)),(2,(1,1,-1,1,0,0)),(-1,(1,1,-1,1,0,1)),(2,(1,1,0,0,0,-1)),(13,(1,1,0,0,0,0))]
def typedRowShape32_809 : LPoly := [(2,(1,1,0,0,0,1)),(4,(1,1,0,1,0,0)),(2,(1,1,0,1,0,1)),(2,(1,1,1,0,0,-1)),(4,(1,1,1,0,0,0))]
def typedRowShape32_810 : LPoly := ((typedRowShape32_805++typedRowShape32_806)++(typedRowShape32_807++(typedRowShape32_808++typedRowShape32_809)))
def SixDet32RootSum2Val : UPoly := [(2,typedRowShape32_782),(3,typedRowShape32_783),(4,typedRowShape32_784),(5,typedRowShape32_785),(6,typedRowShape32_786),(7,typedRowShape32_789),(8,typedRowShape32_793),(9,typedRowShape32_798),(10,typedRowShape32_804),(11,typedRowShape32_810)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32RootSum2Eq : addUP SixDet32RootTerm2Val [] = SixDet32RootSum2Val := by decide +kernel

def typedRowShape32_811 : LPoly := [(-2,(0,0,0,0,0,0))]
def typedRowShape32_812 : LPoly := [(1,(0,-1,0,0,0,0)),(-46,(0,0,0,0,0,0)),(1,(0,1,0,0,0,0))]
def typedRowShape32_813 : LPoly := [(19,(0,-1,0,0,0,0)),(-438,(0,0,0,0,0,0)),(19,(0,1,0,0,0,0))]
def typedRowShape32_814 : LPoly := [(1,(-1,-1,0,0,0,0)),(-1,(-1,0,0,0,0,0)),(-1,(-1,0,0,0,1,0)),(1,(-1,1,0,0,1,0)),(144,(0,-1,0,0,0,0)),(-2,(0,0,-1,0,0,0)),(-2,(0,0,0,-1,0,0)),(-2,(0,0,0,0,0,-1)),(-2248,(0,0,0,0,0,0)),(-2,(0,0,0,0,0,1)),(-2,(0,0,0,1,0,0)),(-2,(0,0,1,0,0,0)),(144,(0,1,0,0,0,0)),(1,(1,-1,0,0,-1,0)),(-1,(1,0,0,0,-1,0)),(-1,(1,0,0,0,0,0)),(1,(1,1,0,0,0,0))]
def typedRowShape32_815 : LPoly := [(14,(-1,-1,0,0,0,0)),(-14,(-1,0,0,0,0,0)),(-14,(-1,0,0,0,1,0)),(14,(-1,1,0,0,1,0)),(1,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,0,0)),(-1,(0,-1,0,0,-1,0)),(1,(0,-1,0,0,0,-1)),(562,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(1,(0,-1,0,1,0,0)),(1,(0,-1,1,0,0,0)),(-28,(0,0,-1,0,0,0)),(-22,(0,0,0,-1,0,0)),(-28,(0,0,0,0,0,-1)),(-6782,(0,0,0,0,0,0)),(-28,(0,0,0,0,0,1)),(-22,(0,0,0,1,0,0)),(-28,(0,0,1,0,0,0)),(1,(0,1,-1,0,0,0))]
def typedRowShape32_816 : LPoly := [(1,(0,1,0,-1,0,0)),(1,(0,1,0,0,0,-1)),(562,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(-1,(0,1,0,0,1,0)),(1,(0,1,0,1,0,0)),(1,(0,1,1,0,0,0)),(14,(1,-1,0,0,-1,0)),(-14,(1,0,0,0,-1,0)),(-14,(1,0,0,0,0,0)),(14,(1,1,0,0,0,0))]
def typedRowShape32_817 : LPoly := (typedRowShape32_815++typedRowShape32_816)
def typedRowShape32_818 : LPoly := [(1,(-1,-1,0,-1,0,0)),(73,(-1,-1,0,0,0,0)),(-1,(-1,0,0,-1,0,0)),(-73,(-1,0,0,0,0,0)),(-73,(-1,0,0,0,1,0)),(-1,(-1,0,0,1,1,0)),(73,(-1,1,0,0,1,0)),(1,(-1,1,0,1,1,0)),(10,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,-1,0)),(8,(0,-1,0,-1,0,0)),(-11,(0,-1,0,0,-1,0)),(10,(0,-1,0,0,0,-1)),(1216,(0,-1,0,0,0,0)),(10,(0,-1,0,0,0,1)),(8,(0,-1,0,1,0,0)),(10,(0,-1,1,0,0,0)),(-148,(0,0,-1,0,0,0)),(-2,(0,0,-1,0,0,1)),(-2,(0,0,-1,1,0,0))]
def typedRowShape32_819 : LPoly := [(-2,(0,0,0,-1,0,-1)),(-92,(0,0,0,-1,0,0)),(-148,(0,0,0,0,0,-1)),(-12300,(0,0,0,0,0,0)),(-148,(0,0,0,0,0,1)),(-92,(0,0,0,1,0,0)),(-2,(0,0,0,1,0,1)),(-2,(0,0,1,-1,0,0)),(-2,(0,0,1,0,0,-1)),(-148,(0,0,1,0,0,0)),(10,(0,1,-1,0,0,0)),(8,(0,1,0,-1,0,0)),(10,(0,1,0,0,0,-1)),(1216,(0,1,0,0,0,0)),(10,(0,1,0,0,0,1)),(-11,(0,1,0,0,1,0)),(8,(0,1,0,1,0,0)),(1,(0,1,0,1,1,0)),(10,(0,1,1,0,0,0)),(1,(1,-1,0,-1,-1,0))]
def typedRowShape32_820 : LPoly := [(73,(1,-1,0,0,-1,0)),(-1,(1,0,0,-1,-1,0)),(-73,(1,0,0,0,-1,0)),(-73,(1,0,0,0,0,0)),(-1,(1,0,0,1,0,0)),(73,(1,1,0,0,0,0)),(1,(1,1,0,1,0,0))]
def typedRowShape32_821 : LPoly := (typedRowShape32_818++(typedRowShape32_819++typedRowShape32_820))
def typedRowShape32_822 : LPoly := [(1,(-1,-1,-1,0,0,0)),(7,(-1,-1,0,-1,0,0)),(1,(-1,-1,0,0,0,-1)),(178,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,0,1)),(1,(-1,-1,1,0,0,0)),(-1,(-1,0,-1,0,0,0)),(-1,(-1,0,-1,0,1,0)),(-7,(-1,0,0,-1,0,0)),(-1,(-1,0,0,0,0,-1)),(-178,(-1,0,0,0,0,0)),(-1,(-1,0,0,0,0,1)),(-1,(-1,0,0,0,1,-1)),(-178,(-1,0,0,0,1,0)),(-1,(-1,0,0,0,1,1)),(-7,(-1,0,0,1,1,0)),(-1,(-1,0,1,0,0,0)),(-1,(-1,0,1,0,1,0)),(1,(-1,1,-1,0,1,0)),(1,(-1,1,0,0,1,-1))]
def typedRowShape32_823 : LPoly := [(178,(-1,1,0,0,1,0)),(1,(-1,1,0,0,1,1)),(7,(-1,1,0,1,1,0)),(1,(-1,1,1,0,1,0)),(35,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1)),(1,(0,-1,-1,1,0,0)),(7,(0,-1,0,-1,-1,0)),(1,(0,-1,0,-1,0,-1)),(23,(0,-1,0,-1,0,0)),(-41,(0,-1,0,0,-1,0)),(35,(0,-1,0,0,0,-1)),(1462,(0,-1,0,0,0,0)),(35,(0,-1,0,0,0,1)),(23,(0,-1,0,1,0,0)),(1,(0,-1,0,1,0,1)),(1,(0,-1,1,-1,0,0)),(1,(0,-1,1,0,0,-1)),(35,(0,-1,1,0,0,0)),(-372,(0,0,-1,0,0,0))]
def typedRowShape32_824 : LPoly := [(-20,(0,0,-1,0,0,1)),(-14,(0,0,-1,1,0,0)),(2,(0,0,-1,1,0,1)),(-14,(0,0,0,-1,0,-1)),(-184,(0,0,0,-1,0,0)),(-372,(0,0,0,0,0,-1)),(-13166,(0,0,0,0,0,0)),(-372,(0,0,0,0,0,1)),(-184,(0,0,0,1,0,0)),(-14,(0,0,0,1,0,1)),(2,(0,0,1,-1,0,-1)),(-14,(0,0,1,-1,0,0)),(-20,(0,0,1,0,0,-1)),(-372,(0,0,1,0,0,0)),(35,(0,1,-1,0,0,0)),(1,(0,1,-1,0,0,1)),(1,(0,1,-1,1,0,0)),(1,(0,1,0,-1,0,-1)),(23,(0,1,0,-1,0,0)),(35,(0,1,0,0,0,-1))]
def typedRowShape32_825 : LPoly := [(1462,(0,1,0,0,0,0)),(35,(0,1,0,0,0,1)),(-41,(0,1,0,0,1,0)),(23,(0,1,0,1,0,0)),(1,(0,1,0,1,0,1)),(7,(0,1,0,1,1,0)),(1,(0,1,1,-1,0,0)),(1,(0,1,1,0,0,-1)),(35,(0,1,1,0,0,0)),(1,(1,-1,-1,0,-1,0)),(7,(1,-1,0,-1,-1,0)),(1,(1,-1,0,0,-1,-1)),(178,(1,-1,0,0,-1,0)),(1,(1,-1,0,0,-1,1)),(1,(1,-1,1,0,-1,0)),(-1,(1,0,-1,0,-1,0)),(-1,(1,0,-1,0,0,0)),(-7,(1,0,0,-1,-1,0)),(-1,(1,0,0,0,-1,-1)),(-178,(1,0,0,0,-1,0))]
def typedRowShape32_826 : LPoly := [(-1,(1,0,0,0,-1,1)),(-1,(1,0,0,0,0,-1)),(-178,(1,0,0,0,0,0)),(-1,(1,0,0,0,0,1)),(-7,(1,0,0,1,0,0)),(-1,(1,0,1,0,-1,0)),(-1,(1,0,1,0,0,0)),(1,(1,1,-1,0,0,0)),(1,(1,1,0,0,0,-1)),(178,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(7,(1,1,0,1,0,0)),(1,(1,1,1,0,0,0))]
def typedRowShape32_827 : LPoly := ((typedRowShape32_822++typedRowShape32_823)++(typedRowShape32_824++(typedRowShape32_825++typedRowShape32_826)))
def typedRowShape32_828 : LPoly := [(6,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,-1,0,-1)),(16,(-1,-1,0,-1,0,0)),(5,(-1,-1,0,0,0,-1)),(206,(-1,-1,0,0,0,0)),(5,(-1,-1,0,0,0,1)),(1,(-1,-1,1,-1,0,0)),(6,(-1,-1,1,0,0,0)),(-6,(-1,0,-1,0,0,0)),(-5,(-1,0,-1,0,1,0)),(-1,(-1,0,-1,1,1,0)),(-1,(-1,0,0,-1,0,-1)),(-16,(-1,0,0,-1,0,0)),(-5,(-1,0,0,0,0,-1)),(-206,(-1,0,0,0,0,0)),(-5,(-1,0,0,0,0,1)),(-6,(-1,0,0,0,1,-1)),(-206,(-1,0,0,0,1,0)),(-6,(-1,0,0,0,1,1)),(-16,(-1,0,0,1,1,0))]
def typedRowShape32_829 : LPoly := [(-1,(-1,0,0,1,1,1)),(-1,(-1,0,1,-1,0,0)),(-6,(-1,0,1,0,0,0)),(-5,(-1,0,1,0,1,0)),(5,(-1,1,-1,0,1,0)),(1,(-1,1,-1,1,1,0)),(6,(-1,1,0,0,1,-1)),(206,(-1,1,0,0,1,0)),(6,(-1,1,0,0,1,1)),(16,(-1,1,0,1,1,0)),(1,(-1,1,0,1,1,1)),(5,(-1,1,1,0,1,0)),(-1,(0,-1,-1,0,-1,0)),(52,(0,-1,-1,0,0,0)),(6,(0,-1,-1,0,0,1)),(4,(0,-1,-1,1,0,0)),(-1,(0,-1,-1,1,0,1)),(1,(0,-1,0,-1,-1,-1)),(16,(0,-1,0,-1,-1,0)),(4,(0,-1,0,-1,0,-1))]
def typedRowShape32_830 : LPoly := [(30,(0,-1,0,-1,0,0)),(-1,(0,-1,0,0,-1,-1)),(-61,(0,-1,0,0,-1,0)),(-1,(0,-1,0,0,-1,1)),(52,(0,-1,0,0,0,-1)),(926,(0,-1,0,0,0,0)),(52,(0,-1,0,0,0,1)),(30,(0,-1,0,1,0,0)),(4,(0,-1,0,1,0,1)),(1,(0,-1,1,-1,-1,0)),(-1,(0,-1,1,-1,0,-1)),(4,(0,-1,1,-1,0,0)),(-1,(0,-1,1,0,-1,0)),(6,(0,-1,1,0,0,-1)),(52,(0,-1,1,0,0,0)),(-457,(0,0,-1,0,0,0)),(-66,(0,0,-1,0,0,1)),(-32,(0,0,-1,1,0,0)),(10,(0,0,-1,1,0,1)),(-32,(0,0,0,-1,0,-1))]
def typedRowShape32_831 : LPoly := [(-184,(0,0,0,-1,0,0)),(-457,(0,0,0,0,0,-1)),(-7830,(0,0,0,0,0,0)),(-457,(0,0,0,0,0,1)),(-184,(0,0,0,1,0,0)),(-32,(0,0,0,1,0,1)),(10,(0,0,1,-1,0,-1)),(-32,(0,0,1,-1,0,0)),(-66,(0,0,1,0,0,-1)),(-457,(0,0,1,0,0,0)),(52,(0,1,-1,0,0,0)),(6,(0,1,-1,0,0,1)),(-1,(0,1,-1,0,1,0)),(4,(0,1,-1,1,0,0)),(-1,(0,1,-1,1,0,1)),(1,(0,1,-1,1,1,0)),(4,(0,1,0,-1,0,-1)),(30,(0,1,0,-1,0,0)),(52,(0,1,0,0,0,-1)),(926,(0,1,0,0,0,0))]
def typedRowShape32_832 : LPoly := [(52,(0,1,0,0,0,1)),(-1,(0,1,0,0,1,-1)),(-61,(0,1,0,0,1,0)),(-1,(0,1,0,0,1,1)),(30,(0,1,0,1,0,0)),(4,(0,1,0,1,0,1)),(16,(0,1,0,1,1,0)),(1,(0,1,0,1,1,1)),(-1,(0,1,1,-1,0,-1)),(4,(0,1,1,-1,0,0)),(6,(0,1,1,0,0,-1)),(52,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0)),(5,(1,-1,-1,0,-1,0)),(1,(1,-1,0,-1,-1,-1)),(16,(1,-1,0,-1,-1,0)),(6,(1,-1,0,0,-1,-1)),(206,(1,-1,0,0,-1,0)),(6,(1,-1,0,0,-1,1)),(1,(1,-1,1,-1,-1,0))]
def typedRowShape32_833 : LPoly := [(5,(1,-1,1,0,-1,0)),(-5,(1,0,-1,0,-1,0)),(-6,(1,0,-1,0,0,0)),(-1,(1,0,-1,1,0,0)),(-1,(1,0,0,-1,-1,-1)),(-16,(1,0,0,-1,-1,0)),(-6,(1,0,0,0,-1,-1)),(-206,(1,0,0,0,-1,0)),(-6,(1,0,0,0,-1,1)),(-5,(1,0,0,0,0,-1)),(-206,(1,0,0,0,0,0)),(-5,(1,0,0,0,0,1)),(-16,(1,0,0,1,0,0)),(-1,(1,0,0,1,0,1)),(-1,(1,0,1,-1,-1,0)),(-5,(1,0,1,0,-1,0)),(-6,(1,0,1,0,0,0)),(6,(1,1,-1,0,0,0)),(1,(1,1,-1,1,0,0)),(5,(1,1,0,0,0,-1))]
def typedRowShape32_834 : LPoly := [(206,(1,1,0,0,0,0)),(5,(1,1,0,0,0,1)),(16,(1,1,0,1,0,0)),(1,(1,1,0,1,0,1)),(6,(1,1,1,0,0,0))]
def typedRowShape32_835 : LPoly := ((typedRowShape32_828++(typedRowShape32_829++typedRowShape32_830))++((typedRowShape32_831++typedRowShape32_832)++(typedRowShape32_833++typedRowShape32_834)))
def typedRowShape32_836 : LPoly := [(10,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,0,0,1)),(3,(-1,-1,0,-1,0,-1)),(14,(-1,-1,0,-1,0,0)),(7,(-1,-1,0,0,0,-1)),(99,(-1,-1,0,0,0,0)),(7,(-1,-1,0,0,0,1)),(-1,(-1,-1,1,-1,0,-1)),(3,(-1,-1,1,-1,0,0)),(1,(-1,-1,1,0,0,-1)),(10,(-1,-1,1,0,0,0)),(-10,(-1,0,-1,0,0,0)),(-1,(-1,0,-1,0,0,1)),(-7,(-1,0,-1,0,1,0)),(-1,(-1,0,-1,0,1,1)),(-3,(-1,0,-1,1,1,0)),(1,(-1,0,-1,1,1,1)),(-3,(-1,0,0,-1,0,-1)),(-14,(-1,0,0,-1,0,0)),(-7,(-1,0,0,0,0,-1))]
def typedRowShape32_837 : LPoly := [(-99,(-1,0,0,0,0,0)),(-7,(-1,0,0,0,0,1)),(-10,(-1,0,0,0,1,-1)),(-99,(-1,0,0,0,1,0)),(-10,(-1,0,0,0,1,1)),(-14,(-1,0,0,1,1,0)),(-3,(-1,0,0,1,1,1)),(1,(-1,0,1,-1,0,-1)),(-3,(-1,0,1,-1,0,0)),(-1,(-1,0,1,0,0,-1)),(-10,(-1,0,1,0,0,0)),(-1,(-1,0,1,0,1,-1)),(-7,(-1,0,1,0,1,0)),(7,(-1,1,-1,0,1,0)),(1,(-1,1,-1,0,1,1)),(3,(-1,1,-1,1,1,0)),(-1,(-1,1,-1,1,1,1)),(10,(-1,1,0,0,1,-1)),(99,(-1,1,0,0,1,0)),(10,(-1,1,0,0,1,1))]
def typedRowShape32_838 : LPoly := [(14,(-1,1,0,1,1,0)),(3,(-1,1,0,1,1,1)),(1,(-1,1,1,0,1,-1)),(7,(-1,1,1,0,1,0)),(-3,(0,-1,-1,0,-1,0)),(31,(0,-1,-1,0,0,0)),(10,(0,-1,-1,0,0,1)),(5,(0,-1,-1,1,0,0)),(-2,(0,-1,-1,1,0,1)),(3,(0,-1,0,-1,-1,-1)),(14,(0,-1,0,-1,-1,0)),(5,(0,-1,0,-1,0,-1)),(18,(0,-1,0,-1,0,0)),(-3,(0,-1,0,0,-1,-1)),(-31,(0,-1,0,0,-1,0)),(-3,(0,-1,0,0,-1,1)),(31,(0,-1,0,0,0,-1)),(272,(0,-1,0,0,0,0)),(31,(0,-1,0,0,0,1)),(18,(0,-1,0,1,0,0))]
def typedRowShape32_839 : LPoly := [(5,(0,-1,0,1,0,1)),(-1,(0,-1,1,-1,-1,-1)),(3,(0,-1,1,-1,-1,0)),(-2,(0,-1,1,-1,0,-1)),(5,(0,-1,1,-1,0,0)),(-3,(0,-1,1,0,-1,0)),(10,(0,-1,1,0,0,-1)),(31,(0,-1,1,0,0,0)),(-251,(0,0,-1,0,0,0)),(-82,(0,0,-1,0,0,1)),(-28,(0,0,-1,1,0,0)),(12,(0,0,-1,1,0,1)),(-28,(0,0,0,-1,0,-1)),(-88,(0,0,0,-1,0,0)),(-251,(0,0,0,0,0,-1)),(-2276,(0,0,0,0,0,0)),(-251,(0,0,0,0,0,1)),(-88,(0,0,0,1,0,0)),(-28,(0,0,0,1,0,1)),(12,(0,0,1,-1,0,-1))]
def typedRowShape32_840 : LPoly := [(-28,(0,0,1,-1,0,0)),(-82,(0,0,1,0,0,-1)),(-251,(0,0,1,0,0,0)),(31,(0,1,-1,0,0,0)),(10,(0,1,-1,0,0,1)),(-3,(0,1,-1,0,1,0)),(5,(0,1,-1,1,0,0)),(-2,(0,1,-1,1,0,1)),(3,(0,1,-1,1,1,0)),(-1,(0,1,-1,1,1,1)),(5,(0,1,0,-1,0,-1)),(18,(0,1,0,-1,0,0)),(31,(0,1,0,0,0,-1)),(272,(0,1,0,0,0,0)),(31,(0,1,0,0,0,1)),(-3,(0,1,0,0,1,-1)),(-31,(0,1,0,0,1,0)),(-3,(0,1,0,0,1,1)),(18,(0,1,0,1,0,0)),(5,(0,1,0,1,0,1))]
def typedRowShape32_841 : LPoly := [(14,(0,1,0,1,1,0)),(3,(0,1,0,1,1,1)),(-2,(0,1,1,-1,0,-1)),(5,(0,1,1,-1,0,0)),(10,(0,1,1,0,0,-1)),(31,(0,1,1,0,0,0)),(-3,(0,1,1,0,1,0)),(7,(1,-1,-1,0,-1,0)),(1,(1,-1,-1,0,-1,1)),(3,(1,-1,0,-1,-1,-1)),(14,(1,-1,0,-1,-1,0)),(10,(1,-1,0,0,-1,-1)),(99,(1,-1,0,0,-1,0)),(10,(1,-1,0,0,-1,1)),(-1,(1,-1,1,-1,-1,-1)),(3,(1,-1,1,-1,-1,0)),(1,(1,-1,1,0,-1,-1)),(7,(1,-1,1,0,-1,0)),(-7,(1,0,-1,0,-1,0)),(-1,(1,0,-1,0,-1,1))]
def typedRowShape32_842 : LPoly := [(-10,(1,0,-1,0,0,0)),(-1,(1,0,-1,0,0,1)),(-3,(1,0,-1,1,0,0)),(1,(1,0,-1,1,0,1)),(-3,(1,0,0,-1,-1,-1)),(-14,(1,0,0,-1,-1,0)),(-10,(1,0,0,0,-1,-1)),(-99,(1,0,0,0,-1,0)),(-10,(1,0,0,0,-1,1)),(-7,(1,0,0,0,0,-1)),(-99,(1,0,0,0,0,0)),(-7,(1,0,0,0,0,1)),(-14,(1,0,0,1,0,0)),(-3,(1,0,0,1,0,1)),(1,(1,0,1,-1,-1,-1)),(-3,(1,0,1,-1,-1,0)),(-1,(1,0,1,0,-1,-1)),(-7,(1,0,1,0,-1,0)),(-1,(1,0,1,0,0,-1)),(-10,(1,0,1,0,0,0))]
def typedRowShape32_843 : LPoly := [(10,(1,1,-1,0,0,0)),(1,(1,1,-1,0,0,1)),(3,(1,1,-1,1,0,0)),(-1,(1,1,-1,1,0,1)),(7,(1,1,0,0,0,-1)),(99,(1,1,0,0,0,0)),(7,(1,1,0,0,0,1)),(14,(1,1,0,1,0,0)),(3,(1,1,0,1,0,1)),(1,(1,1,1,0,0,-1)),(10,(1,1,1,0,0,0))]
def typedRowShape32_844 : LPoly := (((typedRowShape32_836++typedRowShape32_837)++(typedRowShape32_838++typedRowShape32_839))++((typedRowShape32_840++typedRowShape32_841)++(typedRowShape32_842++typedRowShape32_843)))
def typedRowShape32_845 : LPoly := [(4,(-1,-1,-1,0,0,0)),(2,(-1,-1,-1,0,0,1)),(2,(-1,-1,0,-1,0,-1)),(4,(-1,-1,0,-1,0,0)),(2,(-1,-1,0,0,0,-1)),(13,(-1,-1,0,0,0,0)),(2,(-1,-1,0,0,0,1)),(-1,(-1,-1,1,-1,0,-1)),(2,(-1,-1,1,-1,0,0)),(2,(-1,-1,1,0,0,-1)),(4,(-1,-1,1,0,0,0)),(-4,(-1,0,-1,0,0,0)),(-2,(-1,0,-1,0,0,1)),(-2,(-1,0,-1,0,1,0)),(-2,(-1,0,-1,0,1,1)),(-2,(-1,0,-1,1,1,0)),(1,(-1,0,-1,1,1,1)),(-2,(-1,0,0,-1,0,-1)),(-4,(-1,0,0,-1,0,0)),(-2,(-1,0,0,0,0,-1))]
def typedRowShape32_846 : LPoly := [(-13,(-1,0,0,0,0,0)),(-2,(-1,0,0,0,0,1)),(-4,(-1,0,0,0,1,-1)),(-13,(-1,0,0,0,1,0)),(-4,(-1,0,0,0,1,1)),(-4,(-1,0,0,1,1,0)),(-2,(-1,0,0,1,1,1)),(1,(-1,0,1,-1,0,-1)),(-2,(-1,0,1,-1,0,0)),(-2,(-1,0,1,0,0,-1)),(-4,(-1,0,1,0,0,0)),(-2,(-1,0,1,0,1,-1)),(-2,(-1,0,1,0,1,0)),(2,(-1,1,-1,0,1,0)),(2,(-1,1,-1,0,1,1)),(2,(-1,1,-1,1,1,0)),(-1,(-1,1,-1,1,1,1)),(4,(-1,1,0,0,1,-1)),(13,(-1,1,0,0,1,0)),(4,(-1,1,0,0,1,1))]
def typedRowShape32_847 : LPoly := [(4,(-1,1,0,1,1,0)),(2,(-1,1,0,1,1,1)),(2,(-1,1,1,0,1,-1)),(2,(-1,1,1,0,1,0)),(-1,(0,-1,-1,0,-1,0)),(-1,(0,-1,-1,0,-1,1)),(6,(0,-1,-1,0,0,0)),(4,(0,-1,-1,0,0,1)),(2,(0,-1,-1,1,0,0)),(-1,(0,-1,-1,1,0,1)),(2,(0,-1,0,-1,-1,-1)),(4,(0,-1,0,-1,-1,0)),(2,(0,-1,0,-1,0,-1)),(4,(0,-1,0,-1,0,0)),(-1,(0,-1,0,0,-1,-1)),(-3,(0,-1,0,0,-1,0)),(-1,(0,-1,0,0,-1,1)),(6,(0,-1,0,0,0,-1)),(26,(0,-1,0,0,0,0)),(6,(0,-1,0,0,0,1))]
def typedRowShape32_848 : LPoly := [(4,(0,-1,0,1,0,0)),(2,(0,-1,0,1,0,1)),(-1,(0,-1,1,-1,-1,-1)),(2,(0,-1,1,-1,-1,0)),(-1,(0,-1,1,-1,0,-1)),(2,(0,-1,1,-1,0,0)),(-1,(0,-1,1,0,-1,-1)),(-1,(0,-1,1,0,-1,0)),(4,(0,-1,1,0,0,-1)),(6,(0,-1,1,0,0,0)),(-48,(0,0,-1,0,0,0)),(-30,(0,0,-1,0,0,1)),(-8,(0,0,-1,1,0,0)),(4,(0,0,-1,1,0,1)),(-8,(0,0,0,-1,0,-1)),(-16,(0,0,0,-1,0,0)),(-48,(0,0,0,0,0,-1)),(-232,(0,0,0,0,0,0)),(-48,(0,0,0,0,0,1)),(-16,(0,0,0,1,0,0))]
def typedRowShape32_849 : LPoly := [(-8,(0,0,0,1,0,1)),(4,(0,0,1,-1,0,-1)),(-8,(0,0,1,-1,0,0)),(-30,(0,0,1,0,0,-1)),(-48,(0,0,1,0,0,0)),(6,(0,1,-1,0,0,0)),(4,(0,1,-1,0,0,1)),(-1,(0,1,-1,0,1,0)),(-1,(0,1,-1,0,1,1)),(2,(0,1,-1,1,0,0)),(-1,(0,1,-1,1,0,1)),(2,(0,1,-1,1,1,0)),(-1,(0,1,-1,1,1,1)),(2,(0,1,0,-1,0,-1)),(4,(0,1,0,-1,0,0)),(6,(0,1,0,0,0,-1)),(26,(0,1,0,0,0,0)),(6,(0,1,0,0,0,1)),(-1,(0,1,0,0,1,-1)),(-3,(0,1,0,0,1,0))]
def typedRowShape32_850 : LPoly := [(-1,(0,1,0,0,1,1)),(4,(0,1,0,1,0,0)),(2,(0,1,0,1,0,1)),(4,(0,1,0,1,1,0)),(2,(0,1,0,1,1,1)),(-1,(0,1,1,-1,0,-1)),(2,(0,1,1,-1,0,0)),(4,(0,1,1,0,0,-1)),(6,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,-1)),(-1,(0,1,1,0,1,0)),(2,(1,-1,-1,0,-1,0)),(2,(1,-1,-1,0,-1,1)),(2,(1,-1,0,-1,-1,-1)),(4,(1,-1,0,-1,-1,0)),(4,(1,-1,0,0,-1,-1)),(13,(1,-1,0,0,-1,0)),(4,(1,-1,0,0,-1,1)),(-1,(1,-1,1,-1,-1,-1)),(2,(1,-1,1,-1,-1,0))]
def typedRowShape32_851 : LPoly := [(2,(1,-1,1,0,-1,-1)),(2,(1,-1,1,0,-1,0)),(-2,(1,0,-1,0,-1,0)),(-2,(1,0,-1,0,-1,1)),(-4,(1,0,-1,0,0,0)),(-2,(1,0,-1,0,0,1)),(-2,(1,0,-1,1,0,0)),(1,(1,0,-1,1,0,1)),(-2,(1,0,0,-1,-1,-1)),(-4,(1,0,0,-1,-1,0)),(-4,(1,0,0,0,-1,-1)),(-13,(1,0,0,0,-1,0)),(-4,(1,0,0,0,-1,1)),(-2,(1,0,0,0,0,-1)),(-13,(1,0,0,0,0,0)),(-2,(1,0,0,0,0,1)),(-4,(1,0,0,1,0,0)),(-2,(1,0,0,1,0,1)),(1,(1,0,1,-1,-1,-1)),(-2,(1,0,1,-1,-1,0))]
def typedRowShape32_852 : LPoly := [(-2,(1,0,1,0,-1,-1)),(-2,(1,0,1,0,-1,0)),(-2,(1,0,1,0,0,-1)),(-4,(1,0,1,0,0,0)),(4,(1,1,-1,0,0,0)),(2,(1,1,-1,0,0,1)),(2,(1,1,-1,1,0,0)),(-1,(1,1,-1,1,0,1)),(2,(1,1,0,0,0,-1)),(13,(1,1,0,0,0,0)),(2,(1,1,0,0,0,1)),(4,(1,1,0,1,0,0)),(2,(1,1,0,1,0,1)),(2,(1,1,1,0,0,-1)),(4,(1,1,1,0,0,0))]
def typedRowShape32_853 : LPoly := (((typedRowShape32_845++typedRowShape32_846)++(typedRowShape32_847++typedRowShape32_848))++((typedRowShape32_849++typedRowShape32_850)++(typedRowShape32_851++typedRowShape32_852)))
def SixDet32RootSum1Val : UPoly := [(2,typedRowShape32_811),(3,typedRowShape32_812),(4,typedRowShape32_813),(5,typedRowShape32_814),(6,typedRowShape32_817),(7,typedRowShape32_821),(8,typedRowShape32_827),(9,typedRowShape32_835),(10,typedRowShape32_844),(11,typedRowShape32_853)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32RootSum1Eq : addUP SixDet32RootTerm1Val SixDet32RootSum2Val = SixDet32RootSum1Val := by decide +kernel

def typedRowShape32_854 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRowShape32_855 : LPoly := [(28,(0,0,0,0,0,0))]
def typedRowShape32_856 : LPoly := [(335,(0,0,0,0,0,0))]
def typedRowShape32_857 : LPoly := [(1,(-1,0,0,0,0,0)),(1,(-1,0,0,0,1,0)),(1,(0,-1,0,0,0,0)),(1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,-1)),(2246,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(1,(0,0,0,1,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,0)),(1,(1,0,0,0,-1,0)),(1,(1,0,0,0,0,0))]
def typedRowShape32_858 : LPoly := [(18,(-1,0,0,0,0,0)),(18,(-1,0,0,0,1,0)),(19,(0,-1,0,0,0,0)),(19,(0,0,-1,0,0,0)),(16,(0,0,0,-1,0,0)),(19,(0,0,0,0,0,-1)),(9299,(0,0,0,0,0,0)),(19,(0,0,0,0,0,1)),(16,(0,0,0,1,0,0)),(19,(0,0,1,0,0,0)),(19,(0,1,0,0,0,0)),(18,(1,0,0,0,-1,0)),(18,(1,0,0,0,0,0))]
def typedRowShape32_859 : LPoly := [(1,(-1,-1,0,0,0,0)),(1,(-1,0,0,-1,0,0)),(131,(-1,0,0,0,0,0)),(131,(-1,0,0,0,1,0)),(1,(-1,0,0,1,1,0)),(1,(-1,1,0,0,1,0)),(144,(0,-1,0,0,0,0)),(145,(0,0,-1,0,0,0)),(1,(0,0,-1,0,0,1)),(1,(0,0,-1,1,0,0)),(1,(0,0,0,-1,0,-1)),(103,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,0)),(145,(0,0,0,0,0,-1)),(24698,(0,0,0,0,0,0)),(145,(0,0,0,0,0,1)),(1,(0,0,0,0,1,0)),(103,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(1,(0,0,1,-1,0,0))]
def typedRowShape32_860 : LPoly := [(1,(0,0,1,0,0,-1)),(145,(0,0,1,0,0,0)),(144,(0,1,0,0,0,0)),(1,(1,-1,0,0,-1,0)),(1,(1,0,0,-1,-1,0)),(131,(1,0,0,0,-1,0)),(131,(1,0,0,0,0,0)),(1,(1,0,0,1,0,0)),(1,(1,1,0,0,0,0))]
def typedRowShape32_861 : LPoly := (typedRowShape32_859++typedRowShape32_860)
def typedRowShape32_862 : LPoly := [(14,(-1,-1,0,0,0,0)),(1,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,1,0)),(11,(-1,0,0,-1,0,0)),(1,(-1,0,0,0,0,-1)),(498,(-1,0,0,0,0,0)),(1,(-1,0,0,0,0,1)),(1,(-1,0,0,0,1,-1)),(498,(-1,0,0,0,1,0)),(1,(-1,0,0,0,1,1)),(11,(-1,0,0,1,1,0)),(1,(-1,0,1,0,0,0)),(1,(-1,0,1,0,1,0)),(14,(-1,1,0,0,1,0)),(1,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,0,0)),(-1,(0,-1,0,0,-1,0)),(1,(0,-1,0,0,0,-1)),(562,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1))]
def typedRowShape32_863 : LPoly := [(1,(0,-1,0,1,0,0)),(1,(0,-1,1,0,0,0)),(574,(0,0,-1,0,0,0)),(15,(0,0,-1,0,0,1)),(12,(0,0,-1,1,0,0)),(-1,(0,0,-1,1,0,1)),(-1,(0,0,0,-1,-1,0)),(12,(0,0,0,-1,0,-1)),(344,(0,0,0,-1,0,0)),(13,(0,0,0,0,-1,0)),(574,(0,0,0,0,0,-1)),(42331,(0,0,0,0,0,0)),(574,(0,0,0,0,0,1)),(13,(0,0,0,0,1,0)),(344,(0,0,0,1,0,0)),(12,(0,0,0,1,0,1)),(-1,(0,0,0,1,1,0)),(-1,(0,0,1,-1,0,-1)),(12,(0,0,1,-1,0,0)),(15,(0,0,1,0,0,-1))]
def typedRowShape32_864 : LPoly := [(574,(0,0,1,0,0,0)),(1,(0,1,-1,0,0,0)),(1,(0,1,0,-1,0,0)),(1,(0,1,0,0,0,-1)),(562,(0,1,0,0,0,0)),(1,(0,1,0,0,0,1)),(-1,(0,1,0,0,1,0)),(1,(0,1,0,1,0,0)),(1,(0,1,1,0,0,0)),(14,(1,-1,0,0,-1,0)),(1,(1,0,-1,0,-1,0)),(1,(1,0,-1,0,0,0)),(11,(1,0,0,-1,-1,0)),(1,(1,0,0,0,-1,-1)),(498,(1,0,0,0,-1,0)),(1,(1,0,0,0,-1,1)),(1,(1,0,0,0,0,-1)),(498,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1)),(11,(1,0,0,1,0,0))]
def typedRowShape32_865 : LPoly := [(1,(1,0,1,0,-1,0)),(1,(1,0,1,0,0,0)),(14,(1,1,0,0,0,0))]
def typedRowShape32_866 : LPoly := ((typedRowShape32_862++typedRowShape32_863)++(typedRowShape32_864++typedRowShape32_865))
def typedRowShape32_867 : LPoly := [(1,(-1,-1,0,-1,0,0)),(73,(-1,-1,0,0,0,0)),(10,(-1,0,-1,0,0,0)),(9,(-1,0,-1,0,1,0)),(1,(-1,0,-1,1,1,0)),(1,(-1,0,0,-1,0,-1)),(46,(-1,0,0,-1,0,0)),(9,(-1,0,0,0,0,-1)),(1063,(-1,0,0,0,0,0)),(9,(-1,0,0,0,0,1)),(10,(-1,0,0,0,1,-1)),(1063,(-1,0,0,0,1,0)),(10,(-1,0,0,0,1,1)),(46,(-1,0,0,1,1,0)),(1,(-1,0,0,1,1,1)),(1,(-1,0,1,-1,0,0)),(10,(-1,0,1,0,0,0)),(9,(-1,0,1,0,1,0)),(73,(-1,1,0,0,1,0)),(1,(-1,1,0,1,1,0))]
def typedRowShape32_868 : LPoly := [(10,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,-1,0)),(8,(0,-1,0,-1,0,0)),(-11,(0,-1,0,0,-1,0)),(10,(0,-1,0,0,0,-1)),(1216,(0,-1,0,0,0,0)),(10,(0,-1,0,0,0,1)),(8,(0,-1,0,1,0,0)),(10,(0,-1,1,0,0,0)),(1267,(0,0,-1,0,0,0)),(84,(0,0,-1,0,0,1)),(53,(0,0,-1,1,0,0)),(-10,(0,0,-1,1,0,1)),(-8,(0,0,0,-1,-1,0)),(53,(0,0,0,-1,0,-1)),(641,(0,0,0,-1,0,0)),(63,(0,0,0,0,-1,0)),(1267,(0,0,0,0,0,-1)),(45914,(0,0,0,0,0,0)),(1267,(0,0,0,0,0,1))]
def typedRowShape32_869 : LPoly := [(63,(0,0,0,0,1,0)),(641,(0,0,0,1,0,0)),(53,(0,0,0,1,0,1)),(-8,(0,0,0,1,1,0)),(-10,(0,0,1,-1,0,-1)),(53,(0,0,1,-1,0,0)),(84,(0,0,1,0,0,-1)),(1267,(0,0,1,0,0,0)),(10,(0,1,-1,0,0,0)),(8,(0,1,0,-1,0,0)),(10,(0,1,0,0,0,-1)),(1216,(0,1,0,0,0,0)),(10,(0,1,0,0,0,1)),(-11,(0,1,0,0,1,0)),(8,(0,1,0,1,0,0)),(1,(0,1,0,1,1,0)),(10,(0,1,1,0,0,0)),(1,(1,-1,0,-1,-1,0)),(73,(1,-1,0,0,-1,0)),(9,(1,0,-1,0,-1,0))]
def typedRowShape32_870 : LPoly := [(10,(1,0,-1,0,0,0)),(1,(1,0,-1,1,0,0)),(1,(1,0,0,-1,-1,-1)),(46,(1,0,0,-1,-1,0)),(10,(1,0,0,0,-1,-1)),(1063,(1,0,0,0,-1,0)),(10,(1,0,0,0,-1,1)),(9,(1,0,0,0,0,-1)),(1063,(1,0,0,0,0,0)),(9,(1,0,0,0,0,1)),(46,(1,0,0,1,0,0)),(1,(1,0,0,1,0,1)),(1,(1,0,1,-1,-1,0)),(9,(1,0,1,0,-1,0)),(10,(1,0,1,0,0,0)),(73,(1,1,0,0,0,0)),(1,(1,1,0,1,0,0))]
def typedRowShape32_871 : LPoly := ((typedRowShape32_867++typedRowShape32_868)++(typedRowShape32_869++typedRowShape32_870))
def typedRowShape32_872 : LPoly := [(1,(-1,-1,-1,0,0,0)),(7,(-1,-1,0,-1,0,0)),(1,(-1,-1,0,0,0,-1)),(178,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,0,1)),(1,(-1,-1,1,0,0,0)),(36,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,0,1)),(29,(-1,0,-1,0,1,0)),(1,(-1,0,-1,0,1,1)),(7,(-1,0,-1,1,1,0)),(-1,(-1,0,-1,1,1,1)),(7,(-1,0,0,-1,0,-1)),(91,(-1,0,0,-1,0,0)),(29,(-1,0,0,0,0,-1)),(1270,(-1,0,0,0,0,0)),(29,(-1,0,0,0,0,1)),(36,(-1,0,0,0,1,-1)),(1270,(-1,0,0,0,1,0)),(36,(-1,0,0,0,1,1))]
def typedRowShape32_873 : LPoly := [(91,(-1,0,0,1,1,0)),(7,(-1,0,0,1,1,1)),(-1,(-1,0,1,-1,0,-1)),(7,(-1,0,1,-1,0,0)),(1,(-1,0,1,0,0,-1)),(36,(-1,0,1,0,0,0)),(1,(-1,0,1,0,1,-1)),(29,(-1,0,1,0,1,0)),(1,(-1,1,-1,0,1,0)),(1,(-1,1,0,0,1,-1)),(178,(-1,1,0,0,1,0)),(1,(-1,1,0,0,1,1)),(7,(-1,1,0,1,1,0)),(1,(-1,1,1,0,1,0)),(35,(0,-1,-1,0,0,0)),(1,(0,-1,-1,0,0,1)),(1,(0,-1,-1,1,0,0)),(7,(0,-1,0,-1,-1,0)),(1,(0,-1,0,-1,0,-1)),(23,(0,-1,0,-1,0,0))]
def typedRowShape32_874 : LPoly := [(-41,(0,-1,0,0,-1,0)),(35,(0,-1,0,0,0,-1)),(1462,(0,-1,0,0,0,0)),(35,(0,-1,0,0,0,1)),(23,(0,-1,0,1,0,0)),(1,(0,-1,0,1,0,1)),(1,(0,-1,1,-1,0,0)),(1,(0,-1,1,0,0,-1)),(35,(0,-1,1,0,0,0)),(1,(0,0,-1,0,-1,0)),(1555,(0,0,-1,0,0,0)),(220,(0,0,-1,0,0,1)),(1,(0,0,-1,0,1,0)),(108,(0,0,-1,1,0,0)),(-33,(0,0,-1,1,0,1)),(-1,(0,0,-1,1,1,0)),(-1,(0,0,0,-1,-1,-1)),(-22,(0,0,0,-1,-1,0)),(108,(0,0,0,-1,0,-1)),(668,(0,0,0,-1,0,0))]
def typedRowShape32_875 : LPoly := [(1,(0,0,0,0,-1,-1)),(143,(0,0,0,0,-1,0)),(1,(0,0,0,0,-1,1)),(1555,(0,0,0,0,0,-1)),(30047,(0,0,0,0,0,0)),(1555,(0,0,0,0,0,1)),(1,(0,0,0,0,1,-1)),(143,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(668,(0,0,0,1,0,0)),(108,(0,0,0,1,0,1)),(-22,(0,0,0,1,1,0)),(-1,(0,0,0,1,1,1)),(-1,(0,0,1,-1,-1,0)),(-33,(0,0,1,-1,0,-1)),(108,(0,0,1,-1,0,0)),(1,(0,0,1,0,-1,0)),(220,(0,0,1,0,0,-1)),(1555,(0,0,1,0,0,0)),(1,(0,0,1,0,1,0))]
def typedRowShape32_876 : LPoly := [(35,(0,1,-1,0,0,0)),(1,(0,1,-1,0,0,1)),(1,(0,1,-1,1,0,0)),(1,(0,1,0,-1,0,-1)),(23,(0,1,0,-1,0,0)),(35,(0,1,0,0,0,-1)),(1462,(0,1,0,0,0,0)),(35,(0,1,0,0,0,1)),(-41,(0,1,0,0,1,0)),(23,(0,1,0,1,0,0)),(1,(0,1,0,1,0,1)),(7,(0,1,0,1,1,0)),(1,(0,1,1,-1,0,0)),(1,(0,1,1,0,0,-1)),(35,(0,1,1,0,0,0)),(1,(1,-1,-1,0,-1,0)),(7,(1,-1,0,-1,-1,0)),(1,(1,-1,0,0,-1,-1)),(178,(1,-1,0,0,-1,0)),(1,(1,-1,0,0,-1,1))]
def typedRowShape32_877 : LPoly := [(1,(1,-1,1,0,-1,0)),(29,(1,0,-1,0,-1,0)),(1,(1,0,-1,0,-1,1)),(36,(1,0,-1,0,0,0)),(1,(1,0,-1,0,0,1)),(7,(1,0,-1,1,0,0)),(-1,(1,0,-1,1,0,1)),(7,(1,0,0,-1,-1,-1)),(91,(1,0,0,-1,-1,0)),(36,(1,0,0,0,-1,-1)),(1270,(1,0,0,0,-1,0)),(36,(1,0,0,0,-1,1)),(29,(1,0,0,0,0,-1)),(1270,(1,0,0,0,0,0)),(29,(1,0,0,0,0,1)),(91,(1,0,0,1,0,0)),(7,(1,0,0,1,0,1)),(-1,(1,0,1,-1,-1,-1)),(7,(1,0,1,-1,-1,0)),(1,(1,0,1,0,-1,-1))]
def typedRowShape32_878 : LPoly := [(29,(1,0,1,0,-1,0)),(1,(1,0,1,0,0,-1)),(36,(1,0,1,0,0,0)),(1,(1,1,-1,0,0,0)),(1,(1,1,0,0,0,-1)),(178,(1,1,0,0,0,0)),(1,(1,1,0,0,0,1)),(7,(1,1,0,1,0,0)),(1,(1,1,1,0,0,0))]
def typedRowShape32_879 : LPoly := ((typedRowShape32_872++(typedRowShape32_873++typedRowShape32_874))++((typedRowShape32_875++typedRowShape32_876)++(typedRowShape32_877++typedRowShape32_878)))
def typedRowShape32_880 : LPoly := [(6,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,-1,0,-1)),(16,(-1,-1,0,-1,0,0)),(5,(-1,-1,0,0,0,-1)),(206,(-1,-1,0,0,0,0)),(5,(-1,-1,0,0,0,1)),(1,(-1,-1,1,-1,0,0)),(6,(-1,-1,1,0,0,0)),(56,(-1,0,-1,0,0,0)),(6,(-1,0,-1,0,0,1)),(40,(-1,0,-1,0,1,0)),(6,(-1,0,-1,0,1,1)),(16,(-1,0,-1,1,1,0)),(-5,(-1,0,-1,1,1,1)),(16,(-1,0,0,-1,0,-1)),(86,(-1,0,0,-1,0,0)),(40,(-1,0,0,0,0,-1)),(795,(-1,0,0,0,0,0)),(40,(-1,0,0,0,0,1)),(56,(-1,0,0,0,1,-1))]
def typedRowShape32_881 : LPoly := [(795,(-1,0,0,0,1,0)),(56,(-1,0,0,0,1,1)),(86,(-1,0,0,1,1,0)),(16,(-1,0,0,1,1,1)),(-5,(-1,0,1,-1,0,-1)),(16,(-1,0,1,-1,0,0)),(6,(-1,0,1,0,0,-1)),(56,(-1,0,1,0,0,0)),(6,(-1,0,1,0,1,-1)),(40,(-1,0,1,0,1,0)),(5,(-1,1,-1,0,1,0)),(1,(-1,1,-1,1,1,0)),(6,(-1,1,0,0,1,-1)),(206,(-1,1,0,0,1,0)),(6,(-1,1,0,0,1,1)),(16,(-1,1,0,1,1,0)),(1,(-1,1,0,1,1,1)),(5,(-1,1,1,0,1,0)),(-1,(0,-1,-1,0,-1,0)),(52,(0,-1,-1,0,0,0))]
def typedRowShape32_882 : LPoly := [(6,(0,-1,-1,0,0,1)),(4,(0,-1,-1,1,0,0)),(-1,(0,-1,-1,1,0,1)),(1,(0,-1,0,-1,-1,-1)),(16,(0,-1,0,-1,-1,0)),(4,(0,-1,0,-1,0,-1)),(30,(0,-1,0,-1,0,0)),(-1,(0,-1,0,0,-1,-1)),(-61,(0,-1,0,0,-1,0)),(-1,(0,-1,0,0,-1,1)),(52,(0,-1,0,0,0,-1)),(926,(0,-1,0,0,0,0)),(52,(0,-1,0,0,0,1)),(30,(0,-1,0,1,0,0)),(4,(0,-1,0,1,0,1)),(1,(0,-1,1,-1,-1,0)),(-1,(0,-1,1,-1,0,-1)),(4,(0,-1,1,-1,0,0)),(-1,(0,-1,1,0,-1,0)),(6,(0,-1,1,0,0,-1))]
def typedRowShape32_883 : LPoly := [(52,(0,-1,1,0,0,0)),(5,(0,0,-1,0,-1,0)),(995,(0,0,-1,0,0,0)),(273,(0,0,-1,0,0,1)),(5,(0,0,-1,0,1,0)),(103,(0,0,-1,1,0,0)),(-42,(0,0,-1,1,0,1)),(-4,(0,0,-1,1,1,0)),(1,(0,0,-1,1,1,1)),(-4,(0,0,0,-1,-1,-1)),(-24,(0,0,0,-1,-1,0)),(103,(0,0,0,-1,0,-1)),(370,(0,0,0,-1,0,0)),(5,(0,0,0,0,-1,-1)),(153,(0,0,0,0,-1,0)),(5,(0,0,0,0,-1,1)),(995,(0,0,0,0,0,-1)),(10856,(0,0,0,0,0,0)),(995,(0,0,0,0,0,1)),(5,(0,0,0,0,1,-1))]
def typedRowShape32_884 : LPoly := [(153,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(370,(0,0,0,1,0,0)),(103,(0,0,0,1,0,1)),(-24,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(1,(0,0,1,-1,-1,-1)),(-4,(0,0,1,-1,-1,0)),(-42,(0,0,1,-1,0,-1)),(103,(0,0,1,-1,0,0)),(5,(0,0,1,0,-1,0)),(273,(0,0,1,0,0,-1)),(995,(0,0,1,0,0,0)),(5,(0,0,1,0,1,0)),(52,(0,1,-1,0,0,0)),(6,(0,1,-1,0,0,1)),(-1,(0,1,-1,0,1,0)),(4,(0,1,-1,1,0,0)),(-1,(0,1,-1,1,0,1)),(1,(0,1,-1,1,1,0))]
def typedRowShape32_885 : LPoly := [(4,(0,1,0,-1,0,-1)),(30,(0,1,0,-1,0,0)),(52,(0,1,0,0,0,-1)),(926,(0,1,0,0,0,0)),(52,(0,1,0,0,0,1)),(-1,(0,1,0,0,1,-1)),(-61,(0,1,0,0,1,0)),(-1,(0,1,0,0,1,1)),(30,(0,1,0,1,0,0)),(4,(0,1,0,1,0,1)),(16,(0,1,0,1,1,0)),(1,(0,1,0,1,1,1)),(-1,(0,1,1,-1,0,-1)),(4,(0,1,1,-1,0,0)),(6,(0,1,1,0,0,-1)),(52,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0)),(5,(1,-1,-1,0,-1,0)),(1,(1,-1,0,-1,-1,-1)),(16,(1,-1,0,-1,-1,0))]
def typedRowShape32_886 : LPoly := [(6,(1,-1,0,0,-1,-1)),(206,(1,-1,0,0,-1,0)),(6,(1,-1,0,0,-1,1)),(1,(1,-1,1,-1,-1,0)),(5,(1,-1,1,0,-1,0)),(40,(1,0,-1,0,-1,0)),(6,(1,0,-1,0,-1,1)),(56,(1,0,-1,0,0,0)),(6,(1,0,-1,0,0,1)),(16,(1,0,-1,1,0,0)),(-5,(1,0,-1,1,0,1)),(16,(1,0,0,-1,-1,-1)),(86,(1,0,0,-1,-1,0)),(56,(1,0,0,0,-1,-1)),(795,(1,0,0,0,-1,0)),(56,(1,0,0,0,-1,1)),(40,(1,0,0,0,0,-1)),(795,(1,0,0,0,0,0)),(40,(1,0,0,0,0,1)),(86,(1,0,0,1,0,0))]
def typedRowShape32_887 : LPoly := [(16,(1,0,0,1,0,1)),(-5,(1,0,1,-1,-1,-1)),(16,(1,0,1,-1,-1,0)),(6,(1,0,1,0,-1,-1)),(40,(1,0,1,0,-1,0)),(6,(1,0,1,0,0,-1)),(56,(1,0,1,0,0,0)),(6,(1,1,-1,0,0,0)),(1,(1,1,-1,1,0,0)),(5,(1,1,0,0,0,-1)),(206,(1,1,0,0,0,0)),(5,(1,1,0,0,0,1)),(16,(1,1,0,1,0,0)),(1,(1,1,0,1,0,1)),(6,(1,1,1,0,0,0))]
def typedRowShape32_888 : LPoly := (((typedRowShape32_880++typedRowShape32_881)++(typedRowShape32_882++typedRowShape32_883))++((typedRowShape32_884++typedRowShape32_885)++(typedRowShape32_886++typedRowShape32_887)))
def typedRowShape32_889 : LPoly := [(10,(-1,-1,-1,0,0,0)),(1,(-1,-1,-1,0,0,1)),(3,(-1,-1,0,-1,0,-1)),(14,(-1,-1,0,-1,0,0)),(7,(-1,-1,0,0,0,-1)),(99,(-1,-1,0,0,0,0)),(7,(-1,-1,0,0,0,1)),(-1,(-1,-1,1,-1,0,-1)),(3,(-1,-1,1,-1,0,0)),(1,(-1,-1,1,0,0,-1)),(10,(-1,-1,1,0,0,0)),(35,(-1,0,-1,0,0,0)),(10,(-1,0,-1,0,0,1)),(22,(-1,0,-1,0,1,0)),(10,(-1,0,-1,0,1,1)),(13,(-1,0,-1,1,1,0)),(-6,(-1,0,-1,1,1,1)),(13,(-1,0,0,-1,0,-1)),(34,(-1,0,0,-1,0,0)),(22,(-1,0,0,0,0,-1))]
def typedRowShape32_890 : LPoly := [(223,(-1,0,0,0,0,0)),(22,(-1,0,0,0,0,1)),(35,(-1,0,0,0,1,-1)),(223,(-1,0,0,0,1,0)),(35,(-1,0,0,0,1,1)),(34,(-1,0,0,1,1,0)),(13,(-1,0,0,1,1,1)),(-6,(-1,0,1,-1,0,-1)),(13,(-1,0,1,-1,0,0)),(10,(-1,0,1,0,0,-1)),(35,(-1,0,1,0,0,0)),(10,(-1,0,1,0,1,-1)),(22,(-1,0,1,0,1,0)),(7,(-1,1,-1,0,1,0)),(1,(-1,1,-1,0,1,1)),(3,(-1,1,-1,1,1,0)),(-1,(-1,1,-1,1,1,1)),(10,(-1,1,0,0,1,-1)),(99,(-1,1,0,0,1,0)),(10,(-1,1,0,0,1,1))]
def typedRowShape32_891 : LPoly := [(14,(-1,1,0,1,1,0)),(3,(-1,1,0,1,1,1)),(1,(-1,1,1,0,1,-1)),(7,(-1,1,1,0,1,0)),(-3,(0,-1,-1,0,-1,0)),(31,(0,-1,-1,0,0,0)),(10,(0,-1,-1,0,0,1)),(5,(0,-1,-1,1,0,0)),(-2,(0,-1,-1,1,0,1)),(3,(0,-1,0,-1,-1,-1)),(14,(0,-1,0,-1,-1,0)),(5,(0,-1,0,-1,0,-1)),(18,(0,-1,0,-1,0,0)),(-3,(0,-1,0,0,-1,-1)),(-31,(0,-1,0,0,-1,0)),(-3,(0,-1,0,0,-1,1)),(31,(0,-1,0,0,0,-1)),(272,(0,-1,0,0,0,0)),(31,(0,-1,0,0,0,1)),(18,(0,-1,0,1,0,0))]
def typedRowShape32_892 : LPoly := [(5,(0,-1,0,1,0,1)),(-1,(0,-1,1,-1,-1,-1)),(3,(0,-1,1,-1,-1,0)),(-2,(0,-1,1,-1,0,-1)),(5,(0,-1,1,-1,0,0)),(-3,(0,-1,1,0,-1,0)),(10,(0,-1,1,0,0,-1)),(31,(0,-1,1,0,0,0)),(7,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,-1,1)),(286,(0,0,-1,0,0,0)),(141,(0,0,-1,0,0,1)),(7,(0,0,-1,0,1,0)),(1,(0,0,-1,0,1,1)),(40,(0,0,-1,1,0,0)),(-19,(0,0,-1,1,0,1)),(-4,(0,0,-1,1,1,0)),(2,(0,0,-1,1,1,1)),(-4,(0,0,0,-1,-1,-1)),(-8,(0,0,0,-1,-1,0))]
def typedRowShape32_893 : LPoly := [(40,(0,0,0,-1,0,-1)),(96,(0,0,0,-1,0,0)),(7,(0,0,0,0,-1,-1)),(65,(0,0,0,0,-1,0)),(7,(0,0,0,0,-1,1)),(286,(0,0,0,0,0,-1)),(1835,(0,0,0,0,0,0)),(286,(0,0,0,0,0,1)),(7,(0,0,0,0,1,-1)),(65,(0,0,0,0,1,0)),(7,(0,0,0,0,1,1)),(96,(0,0,0,1,0,0)),(40,(0,0,0,1,0,1)),(-8,(0,0,0,1,1,0)),(-4,(0,0,0,1,1,1)),(2,(0,0,1,-1,-1,-1)),(-4,(0,0,1,-1,-1,0)),(-19,(0,0,1,-1,0,-1)),(40,(0,0,1,-1,0,0)),(1,(0,0,1,0,-1,-1))]
def typedRowShape32_894 : LPoly := [(7,(0,0,1,0,-1,0)),(141,(0,0,1,0,0,-1)),(286,(0,0,1,0,0,0)),(1,(0,0,1,0,1,-1)),(7,(0,0,1,0,1,0)),(31,(0,1,-1,0,0,0)),(10,(0,1,-1,0,0,1)),(-3,(0,1,-1,0,1,0)),(5,(0,1,-1,1,0,0)),(-2,(0,1,-1,1,0,1)),(3,(0,1,-1,1,1,0)),(-1,(0,1,-1,1,1,1)),(5,(0,1,0,-1,0,-1)),(18,(0,1,0,-1,0,0)),(31,(0,1,0,0,0,-1)),(272,(0,1,0,0,0,0)),(31,(0,1,0,0,0,1)),(-3,(0,1,0,0,1,-1)),(-31,(0,1,0,0,1,0)),(-3,(0,1,0,0,1,1))]
def typedRowShape32_895 : LPoly := [(18,(0,1,0,1,0,0)),(5,(0,1,0,1,0,1)),(14,(0,1,0,1,1,0)),(3,(0,1,0,1,1,1)),(-2,(0,1,1,-1,0,-1)),(5,(0,1,1,-1,0,0)),(10,(0,1,1,0,0,-1)),(31,(0,1,1,0,0,0)),(-3,(0,1,1,0,1,0)),(7,(1,-1,-1,0,-1,0)),(1,(1,-1,-1,0,-1,1)),(3,(1,-1,0,-1,-1,-1)),(14,(1,-1,0,-1,-1,0)),(10,(1,-1,0,0,-1,-1)),(99,(1,-1,0,0,-1,0)),(10,(1,-1,0,0,-1,1)),(-1,(1,-1,1,-1,-1,-1)),(3,(1,-1,1,-1,-1,0)),(1,(1,-1,1,0,-1,-1)),(7,(1,-1,1,0,-1,0))]
def typedRowShape32_896 : LPoly := [(22,(1,0,-1,0,-1,0)),(10,(1,0,-1,0,-1,1)),(35,(1,0,-1,0,0,0)),(10,(1,0,-1,0,0,1)),(13,(1,0,-1,1,0,0)),(-6,(1,0,-1,1,0,1)),(13,(1,0,0,-1,-1,-1)),(34,(1,0,0,-1,-1,0)),(35,(1,0,0,0,-1,-1)),(223,(1,0,0,0,-1,0)),(35,(1,0,0,0,-1,1)),(22,(1,0,0,0,0,-1)),(223,(1,0,0,0,0,0)),(22,(1,0,0,0,0,1)),(34,(1,0,0,1,0,0)),(13,(1,0,0,1,0,1)),(-6,(1,0,1,-1,-1,-1)),(13,(1,0,1,-1,-1,0)),(10,(1,0,1,0,-1,-1)),(22,(1,0,1,0,-1,0))]
def typedRowShape32_897 : LPoly := [(10,(1,0,1,0,0,-1)),(35,(1,0,1,0,0,0)),(10,(1,1,-1,0,0,0)),(1,(1,1,-1,0,0,1)),(3,(1,1,-1,1,0,0)),(-1,(1,1,-1,1,0,1)),(7,(1,1,0,0,0,-1)),(99,(1,1,0,0,0,0)),(7,(1,1,0,0,0,1)),(14,(1,1,0,1,0,0)),(3,(1,1,0,1,0,1)),(1,(1,1,1,0,0,-1)),(10,(1,1,1,0,0,0))]
def typedRowShape32_898 : LPoly := (((typedRowShape32_889++typedRowShape32_890)++(typedRowShape32_891++typedRowShape32_892))++((typedRowShape32_893++typedRowShape32_894)++(typedRowShape32_895++(typedRowShape32_896++typedRowShape32_897))))
def typedRowShape32_899 : LPoly := [(4,(-1,-1,-1,0,0,0)),(2,(-1,-1,-1,0,0,1)),(2,(-1,-1,0,-1,0,-1)),(4,(-1,-1,0,-1,0,0)),(2,(-1,-1,0,0,0,-1)),(13,(-1,-1,0,0,0,0)),(2,(-1,-1,0,0,0,1)),(-1,(-1,-1,1,-1,0,-1)),(2,(-1,-1,1,-1,0,0)),(2,(-1,-1,1,0,0,-1)),(4,(-1,-1,1,0,0,0)),(6,(-1,0,-1,0,0,0)),(4,(-1,0,-1,0,0,1)),(4,(-1,0,-1,0,1,0)),(4,(-1,0,-1,0,1,1)),(2,(-1,0,-1,1,1,0)),(-1,(-1,0,-1,1,1,1)),(2,(-1,0,0,-1,0,-1)),(4,(-1,0,0,-1,0,0)),(4,(-1,0,0,0,0,-1))]
def typedRowShape32_900 : LPoly := [(19,(-1,0,0,0,0,0)),(4,(-1,0,0,0,0,1)),(6,(-1,0,0,0,1,-1)),(19,(-1,0,0,0,1,0)),(6,(-1,0,0,0,1,1)),(4,(-1,0,0,1,1,0)),(2,(-1,0,0,1,1,1)),(-1,(-1,0,1,-1,0,-1)),(2,(-1,0,1,-1,0,0)),(4,(-1,0,1,0,0,-1)),(6,(-1,0,1,0,0,0)),(4,(-1,0,1,0,1,-1)),(4,(-1,0,1,0,1,0)),(2,(-1,1,-1,0,1,0)),(2,(-1,1,-1,0,1,1)),(2,(-1,1,-1,1,1,0)),(-1,(-1,1,-1,1,1,1)),(4,(-1,1,0,0,1,-1)),(13,(-1,1,0,0,1,0)),(4,(-1,1,0,0,1,1))]
def typedRowShape32_901 : LPoly := [(4,(-1,1,0,1,1,0)),(2,(-1,1,0,1,1,1)),(2,(-1,1,1,0,1,-1)),(2,(-1,1,1,0,1,0)),(-1,(0,-1,-1,0,-1,0)),(-1,(0,-1,-1,0,-1,1)),(6,(0,-1,-1,0,0,0)),(4,(0,-1,-1,0,0,1)),(2,(0,-1,-1,1,0,0)),(-1,(0,-1,-1,1,0,1)),(2,(0,-1,0,-1,-1,-1)),(4,(0,-1,0,-1,-1,0)),(2,(0,-1,0,-1,0,-1)),(4,(0,-1,0,-1,0,0)),(-1,(0,-1,0,0,-1,-1)),(-3,(0,-1,0,0,-1,0)),(-1,(0,-1,0,0,-1,1)),(6,(0,-1,0,0,0,-1)),(26,(0,-1,0,0,0,0)),(6,(0,-1,0,0,0,1))]
def typedRowShape32_902 : LPoly := [(4,(0,-1,0,1,0,0)),(2,(0,-1,0,1,0,1)),(-1,(0,-1,1,-1,-1,-1)),(2,(0,-1,1,-1,-1,0)),(-1,(0,-1,1,-1,0,-1)),(2,(0,-1,1,-1,0,0)),(-1,(0,-1,1,0,-1,-1)),(-1,(0,-1,1,0,-1,0)),(4,(0,-1,1,0,0,-1)),(6,(0,-1,1,0,0,0)),(2,(0,0,-1,0,-1,0)),(2,(0,0,-1,0,-1,1)),(26,(0,0,-1,0,0,0)),(20,(0,0,-1,0,0,1)),(2,(0,0,-1,0,1,0)),(2,(0,0,-1,0,1,1)),(4,(0,0,-1,1,0,0)),(-2,(0,0,-1,1,0,1)),(4,(0,0,0,-1,0,-1)),(8,(0,0,0,-1,0,0))]
def typedRowShape32_903 : LPoly := [(2,(0,0,0,0,-1,-1)),(6,(0,0,0,0,-1,0)),(2,(0,0,0,0,-1,1)),(26,(0,0,0,0,0,-1)),(102,(0,0,0,0,0,0)),(26,(0,0,0,0,0,1)),(2,(0,0,0,0,1,-1)),(6,(0,0,0,0,1,0)),(2,(0,0,0,0,1,1)),(8,(0,0,0,1,0,0)),(4,(0,0,0,1,0,1)),(-2,(0,0,1,-1,0,-1)),(4,(0,0,1,-1,0,0)),(2,(0,0,1,0,-1,-1)),(2,(0,0,1,0,-1,0)),(20,(0,0,1,0,0,-1)),(26,(0,0,1,0,0,0)),(2,(0,0,1,0,1,-1)),(2,(0,0,1,0,1,0)),(6,(0,1,-1,0,0,0))]
def typedRowShape32_904 : LPoly := [(4,(0,1,-1,0,0,1)),(-1,(0,1,-1,0,1,0)),(-1,(0,1,-1,0,1,1)),(2,(0,1,-1,1,0,0)),(-1,(0,1,-1,1,0,1)),(2,(0,1,-1,1,1,0)),(-1,(0,1,-1,1,1,1)),(2,(0,1,0,-1,0,-1)),(4,(0,1,0,-1,0,0)),(6,(0,1,0,0,0,-1)),(26,(0,1,0,0,0,0)),(6,(0,1,0,0,0,1)),(-1,(0,1,0,0,1,-1)),(-3,(0,1,0,0,1,0)),(-1,(0,1,0,0,1,1)),(4,(0,1,0,1,0,0)),(2,(0,1,0,1,0,1)),(4,(0,1,0,1,1,0)),(2,(0,1,0,1,1,1)),(-1,(0,1,1,-1,0,-1))]
def typedRowShape32_905 : LPoly := [(2,(0,1,1,-1,0,0)),(4,(0,1,1,0,0,-1)),(6,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,-1)),(-1,(0,1,1,0,1,0)),(2,(1,-1,-1,0,-1,0)),(2,(1,-1,-1,0,-1,1)),(2,(1,-1,0,-1,-1,-1)),(4,(1,-1,0,-1,-1,0)),(4,(1,-1,0,0,-1,-1)),(13,(1,-1,0,0,-1,0)),(4,(1,-1,0,0,-1,1)),(-1,(1,-1,1,-1,-1,-1)),(2,(1,-1,1,-1,-1,0)),(2,(1,-1,1,0,-1,-1)),(2,(1,-1,1,0,-1,0)),(4,(1,0,-1,0,-1,0)),(4,(1,0,-1,0,-1,1)),(6,(1,0,-1,0,0,0)),(4,(1,0,-1,0,0,1))]
def typedRowShape32_906 : LPoly := [(2,(1,0,-1,1,0,0)),(-1,(1,0,-1,1,0,1)),(2,(1,0,0,-1,-1,-1)),(4,(1,0,0,-1,-1,0)),(6,(1,0,0,0,-1,-1)),(19,(1,0,0,0,-1,0)),(6,(1,0,0,0,-1,1)),(4,(1,0,0,0,0,-1)),(19,(1,0,0,0,0,0)),(4,(1,0,0,0,0,1)),(4,(1,0,0,1,0,0)),(2,(1,0,0,1,0,1)),(-1,(1,0,1,-1,-1,-1)),(2,(1,0,1,-1,-1,0)),(4,(1,0,1,0,-1,-1)),(4,(1,0,1,0,-1,0)),(4,(1,0,1,0,0,-1)),(6,(1,0,1,0,0,0)),(4,(1,1,-1,0,0,0)),(2,(1,1,-1,0,0,1))]
def typedRowShape32_907 : LPoly := [(2,(1,1,-1,1,0,0)),(-1,(1,1,-1,1,0,1)),(2,(1,1,0,0,0,-1)),(13,(1,1,0,0,0,0)),(2,(1,1,0,0,0,1)),(4,(1,1,0,1,0,0)),(2,(1,1,0,1,0,1)),(2,(1,1,1,0,0,-1)),(4,(1,1,1,0,0,0))]
def typedRowShape32_908 : LPoly := (((typedRowShape32_899++typedRowShape32_900)++(typedRowShape32_901++typedRowShape32_902))++((typedRowShape32_903++typedRowShape32_904)++(typedRowShape32_905++(typedRowShape32_906++typedRowShape32_907))))
def SixDet32RootSum0Val : UPoly := [(0,typedRowShape32_854),(1,typedRowShape32_855),(2,typedRowShape32_856),(3,typedRowShape32_857),(4,typedRowShape32_858),(5,typedRowShape32_861),(6,typedRowShape32_866),(7,typedRowShape32_871),(8,typedRowShape32_879),(9,typedRowShape32_888),(10,typedRowShape32_898),(11,typedRowShape32_908)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32RootSum0Eq : addUP SixDet32RootTerm0Val SixDet32RootSum1Val = SixDet32RootSum0Val := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet32S0_0_1_2_3_4_5_6_7_8_9_10 : detFuel 11 SixDet32M [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] 0 = SixDet32UP := by
  change addUP (mulEntry (Entry.diag 2) (detFuel 10 SixDet32M [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] 1)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 10 SixDet32M [0, 2, 3, 4, 5, 6, 7, 8, 9, 10] 1))) (addUP (negUP (mulEntry (Entry.off (0, 1, 0, 0, 0, 0)) (detFuel 10 SixDet32M [0, 1, 2, 4, 5, 6, 7, 8, 9, 10] 1))) ([]))) = SixDet32UP
  rw [SixDet32S1_1_2_3_4_5_6_7_8_9_10, SixDet32S1_0_2_3_4_5_6_7_8_9_10, SixDet32S1_0_1_2_4_5_6_7_8_9_10]
  rw [SixDet32RootTerm0Eq, SixDet32RootTerm1Eq, SixDet32RootTerm2Eq]
  rw [SixDet32RootSum2Eq, SixDet32RootSum1Eq, SixDet32RootSum0Eq]
  rfl

lemma SixDet32Eq : detFuel 11 SixDet32M (List.finRange 11) 0 = SixDet32UP :=
  SixDet32S0_0_1_2_3_4_5_6_7_8_9_10
end Astra2.BenzenoidSix
end

section
namespace Astra2.BenzenoidSix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.BenzenoidFive (traceAbs_reindex_eq traceAbs_bipartite_le_of_det_le)
open scoped BigOperators Matrix ComplexConjugate
local instance instDecEdgeSixCase32 (H : Finset (ℤ × ℤ)) (u v : ℤ × ℤ × Bool) : Decidable (IsEdge H u v) := by
  unfold IsEdge; infer_instance

def SixCase32H : Finset (ℤ × ℤ) := {(0, 0), (0, 1), (1, -2), (1, -1), (1, 0), (2, -2)}
def SixCase32L : Fin 11 → ℤ × ℤ × Bool
  | ⟨0, _⟩ => (-1, 1, false)
  | ⟨1, _⟩ => (-1, 0, false)
  | ⟨2, _⟩ => (-1, -1, false)
  | ⟨3, _⟩ => (0, 0, false)
  | ⟨4, _⟩ => (0, -1, false)
  | ⟨5, _⟩ => (1, -1, false)
  | ⟨6, _⟩ => (0, -3, false)
  | ⟨7, _⟩ => (0, -2, false)
  | ⟨8, _⟩ => (1, -3, false)
  | ⟨9, _⟩ => (1, -2, false)
  | ⟨10, _⟩ => (2, -3, false)
def SixCase32R : Fin 12 → ℤ × ℤ × Bool
  | ⟨0, _⟩ => (-1, 0, true)
  | ⟨1, _⟩ => (-1, 1, true)
  | ⟨2, _⟩ => (0, -2, true)
  | ⟨3, _⟩ => (0, -1, true)
  | ⟨4, _⟩ => (0, 0, true)
  | ⟨5, _⟩ => (0, 1, true)
  | ⟨6, _⟩ => (1, -3, true)
  | ⟨7, _⟩ => (1, -2, true)
  | ⟨8, _⟩ => (1, -1, true)
  | ⟨9, _⟩ => (1, 0, true)
  | ⟨10, _⟩ => (2, -3, true)
  | ⟨11, _⟩ => (2, -2, true)
def SixCase32V : Fin 11 ⊕ Fin 12 → ℤ × ℤ × Bool
  | Sum.inl i => SixCase32L i
  | Sum.inr j => SixCase32R j
def SixCase32Code (v : ℤ × ℤ × Bool) : Fin 11 ⊕ Fin 12 :=
  if v = (-1, 1, false) then Sum.inl 0 else
  if v = (-1, 0, false) then Sum.inl 1 else
  if v = (-1, -1, false) then Sum.inl 2 else
  if v = (0, 0, false) then Sum.inl 3 else
  if v = (0, -1, false) then Sum.inl 4 else
  if v = (1, -1, false) then Sum.inl 5 else
  if v = (0, -3, false) then Sum.inl 6 else
  if v = (0, -2, false) then Sum.inl 7 else
  if v = (1, -3, false) then Sum.inl 8 else
  if v = (1, -2, false) then Sum.inl 9 else
  if v = (2, -3, false) then Sum.inl 10 else
  if v = (-1, 0, true) then Sum.inr 0 else
  if v = (-1, 1, true) then Sum.inr 1 else
  if v = (0, -2, true) then Sum.inr 2 else
  if v = (0, -1, true) then Sum.inr 3 else
  if v = (0, 0, true) then Sum.inr 4 else
  if v = (0, 1, true) then Sum.inr 5 else
  if v = (1, -3, true) then Sum.inr 6 else
  if v = (1, -2, true) then Sum.inr 7 else
  if v = (1, -1, true) then Sum.inr 8 else
  if v = (1, 0, true) then Sum.inr 9 else
  if v = (2, -3, true) then Sum.inr 10 else
  if v = (2, -2, true) then Sum.inr 11 else
  Sum.inl 0
def SixCase32Adj (i : Fin 11) (j : Fin 12) : Bool :=
  match i.val, j.val with
  | 0, 1 => true
  | 0, 5 => true
  | 1, 0 => true
  | 1, 1 => true
  | 1, 4 => true
  | 2, 0 => true
  | 2, 3 => true
  | 3, 4 => true
  | 3, 5 => true
  | 3, 9 => true
  | 4, 3 => true
  | 4, 4 => true
  | 4, 8 => true
  | 5, 8 => true
  | 5, 9 => true
  | 6, 2 => true
  | 6, 6 => true
  | 7, 2 => true
  | 7, 3 => true
  | 7, 7 => true
  | 8, 6 => true
  | 8, 7 => true
  | 8, 10 => true
  | 9, 7 => true
  | 9, 8 => true
  | 9, 11 => true
  | 10, 10 => true
  | 10, 11 => true
  | _, _ => false
def SixCase32Vec (i : Fin 11) (j : Fin 12) : Exp6 :=
  match i.val, j.val with
  | 4, 4 => (1, 0, 0, 0, 0, 0)
  | 3, 5 => (0, 1, 0, 0, 0, 0)
  | 8, 6 => (0, 0, 1, 0, 0, 0)
  | 9, 8 => (0, 0, 0, 1, 0, 0)
  | 5, 9 => (0, 0, 0, 0, 1, 0)
  | 10, 11 => (0, 0, 0, 0, 0, 1)
  | _, _ => zeroVec
def SixCase32M (i k : Fin 11) : Entry :=
  match i.val, k.val with
  | 0, 0 => Entry.diag 2
  | 0, 1 => Entry.off (0, 0, 0, 0, 0, 0)
  | 0, 3 => Entry.off (0, -1, 0, 0, 0, 0)
  | 1, 0 => Entry.off (0, 0, 0, 0, 0, 0)
  | 1, 1 => Entry.diag 3
  | 1, 2 => Entry.off (0, 0, 0, 0, 0, 0)
  | 1, 3 => Entry.off (0, 0, 0, 0, 0, 0)
  | 1, 4 => Entry.off (-1, 0, 0, 0, 0, 0)
  | 2, 1 => Entry.off (0, 0, 0, 0, 0, 0)
  | 2, 2 => Entry.diag 2
  | 2, 4 => Entry.off (0, 0, 0, 0, 0, 0)
  | 2, 7 => Entry.off (0, 0, 0, 0, 0, 0)
  | 3, 0 => Entry.off (0, 1, 0, 0, 0, 0)
  | 3, 1 => Entry.off (0, 0, 0, 0, 0, 0)
  | 3, 3 => Entry.diag 3
  | 3, 4 => Entry.off (-1, 0, 0, 0, 0, 0)
  | 3, 5 => Entry.off (0, 0, 0, 0, -1, 0)
  | 4, 1 => Entry.off (1, 0, 0, 0, 0, 0)
  | 4, 2 => Entry.off (0, 0, 0, 0, 0, 0)
  | 4, 3 => Entry.off (1, 0, 0, 0, 0, 0)
  | 4, 4 => Entry.diag 3
  | 4, 5 => Entry.off (0, 0, 0, 0, 0, 0)
  | 4, 7 => Entry.off (0, 0, 0, 0, 0, 0)
  | 4, 9 => Entry.off (0, 0, 0, -1, 0, 0)
  | 5, 3 => Entry.off (0, 0, 0, 0, 1, 0)
  | 5, 4 => Entry.off (0, 0, 0, 0, 0, 0)
  | 5, 5 => Entry.diag 2
  | 5, 9 => Entry.off (0, 0, 0, -1, 0, 0)
  | 6, 6 => Entry.diag 2
  | 6, 7 => Entry.off (0, 0, 0, 0, 0, 0)
  | 6, 8 => Entry.off (0, 0, -1, 0, 0, 0)
  | 7, 2 => Entry.off (0, 0, 0, 0, 0, 0)
  | 7, 4 => Entry.off (0, 0, 0, 0, 0, 0)
  | 7, 6 => Entry.off (0, 0, 0, 0, 0, 0)
  | 7, 7 => Entry.diag 3
  | 7, 8 => Entry.off (0, 0, 0, 0, 0, 0)
  | 7, 9 => Entry.off (0, 0, 0, 0, 0, 0)
  | 8, 6 => Entry.off (0, 0, 1, 0, 0, 0)
  | 8, 7 => Entry.off (0, 0, 0, 0, 0, 0)
  | 8, 8 => Entry.diag 3
  | 8, 9 => Entry.off (0, 0, 0, 0, 0, 0)
  | 8, 10 => Entry.off (0, 0, 0, 0, 0, 0)
  | 9, 4 => Entry.off (0, 0, 0, 1, 0, 0)
  | 9, 5 => Entry.off (0, 0, 0, 1, 0, 0)
  | 9, 7 => Entry.off (0, 0, 0, 0, 0, 0)
  | 9, 8 => Entry.off (0, 0, 0, 0, 0, 0)
  | 9, 9 => Entry.diag 3
  | 9, 10 => Entry.off (0, 0, 0, 0, 0, -1)
  | 10, 8 => Entry.off (0, 0, 0, 0, 0, 0)
  | 10, 9 => Entry.off (0, 0, 0, 0, 0, 1)
  | 10, 10 => Entry.diag 2
  | _, _ => Entry.zero
def SixCase32Gauge (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) : ℤ × ℤ × Bool → ℝ := fun v =>
  if v = (-1, 1, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) else
  if v = (-1, 0, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) else
  if v = (-1, -1, false) then 0 else
  if v = (0, 0, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) + (-θ (0, 0, false) (0, 0, true)) else
  if v = (0, -1, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) else
  if v = (1, -1, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) + θ (0, -1, false) (1, -1, true) + (-θ (1, -1, false) (1, -1, true)) else
  if v = (0, -3, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -2, false) (0, -1, true)) + θ (0, -2, false) (0, -2, true) + (-θ (0, -3, false) (0, -2, true)) else
  if v = (0, -2, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -2, false) (0, -1, true)) else
  if v = (1, -3, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -2, false) (0, -1, true)) + θ (0, -2, false) (1, -2, true) + (-θ (1, -3, false) (1, -2, true)) else
  if v = (1, -2, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -2, false) (0, -1, true)) + θ (0, -2, false) (1, -2, true) + (-θ (1, -2, false) (1, -2, true)) else
  if v = (2, -3, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -2, false) (0, -1, true)) + θ (0, -2, false) (1, -2, true) + (-θ (1, -3, false) (1, -2, true)) + θ (1, -3, false) (2, -3, true) + (-θ (2, -3, false) (2, -3, true)) else
  if v = (-1, 0, true) then θ (-1, -1, false) (-1, 0, true) else
  if v = (-1, 1, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) else
  if v = (0, -2, true) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -2, false) (0, -1, true)) + θ (0, -2, false) (0, -2, true) else
  if v = (0, -1, true) then θ (-1, -1, false) (0, -1, true) else
  if v = (0, 0, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) else
  if v = (0, 1, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (0, 1, true) else
  if v = (1, -3, true) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -2, false) (0, -1, true)) + θ (0, -2, false) (0, -2, true) + (-θ (0, -3, false) (0, -2, true)) + θ (0, -3, false) (1, -3, true) else
  if v = (1, -2, true) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -2, false) (0, -1, true)) + θ (0, -2, false) (1, -2, true) else
  if v = (1, -1, true) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) + θ (0, -1, false) (1, -1, true) else
  if v = (1, 0, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) + (-θ (0, 0, false) (0, 0, true)) + θ (0, 0, false) (1, 0, true) else
  if v = (2, -3, true) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -2, false) (0, -1, true)) + θ (0, -2, false) (1, -2, true) + (-θ (1, -3, false) (1, -2, true)) + θ (1, -3, false) (2, -3, true) else
  if v = (2, -2, true) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -2, false) (0, -1, true)) + θ (0, -2, false) (1, -2, true) + (-θ (1, -2, false) (1, -2, true)) + θ (1, -2, false) (2, -2, true) else
  0
def SixCase32Flux (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) : Fin 6 → ℝ
  | ⟨0, _⟩ => θ (0, -1, false) (0, 0, true) + SixCase32Gauge θ (0, -1, false) - SixCase32Gauge θ (0, 0, true)
  | ⟨1, _⟩ => θ (0, 0, false) (0, 1, true) + SixCase32Gauge θ (0, 0, false) - SixCase32Gauge θ (0, 1, true)
  | ⟨2, _⟩ => θ (1, -3, false) (1, -3, true) + SixCase32Gauge θ (1, -3, false) - SixCase32Gauge θ (1, -3, true)
  | ⟨3, _⟩ => θ (1, -2, false) (1, -1, true) + SixCase32Gauge θ (1, -2, false) - SixCase32Gauge θ (1, -1, true)
  | ⟨4, _⟩ => θ (1, -1, false) (1, 0, true) + SixCase32Gauge θ (1, -1, false) - SixCase32Gauge θ (1, 0, true)
  | ⟨5, _⟩ => θ (2, -3, false) (2, -2, true) + SixCase32Gauge θ (2, -3, false) - SixCase32Gauge θ (2, -2, true)
lemma SixCase32Code_left : Function.LeftInverse SixCase32Code SixCase32V := by
  have h : ∀ x : Fin 11 ⊕ Fin 12, SixCase32Code (SixCase32V x) = x := by decide
  exact h

lemma SixCase32V_mem (x : Fin 11 ⊕ Fin 12) : SixCase32V x ∈ verts SixCase32H := by
  have h : ∀ x : Fin 11 ⊕ Fin 12, SixCase32V x ∈ verts SixCase32H := by decide
  exact h x

lemma SixCase32V_card : Fintype.card (Fin 11 ⊕ Fin 12) = (verts SixCase32H).card := by decide

noncomputable def SixCase32Equiv : Fin 11 ⊕ Fin 12 ≃ verts SixCase32H :=
  Equiv.ofBijective (fun x => ⟨SixCase32V x, SixCase32V_mem x⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ h => SixCase32Code_left.injective (congrArg Subtype.val h), by rw [Fintype.card_coe]; exact SixCase32V_card⟩)

lemma SixCase32Edge_LL (i j : Fin 11) : ¬ IsEdge SixCase32H (SixCase32L i) (SixCase32L j) := by
  have h : ∀ i j : Fin 11, ¬ IsEdge SixCase32H (SixCase32L i) (SixCase32L j) := by decide
  exact h i j
lemma SixCase32Edge_RR (i j : Fin 12) : ¬ IsEdge SixCase32H (SixCase32R i) (SixCase32R j) := by
  have h : ∀ i j : Fin 12, ¬ IsEdge SixCase32H (SixCase32R i) (SixCase32R j) := by decide
  exact h i j
lemma SixCase32Edge_LR (i : Fin 11) (j : Fin 12) : IsEdge SixCase32H (SixCase32L i) (SixCase32R j) ↔ SixCase32Adj i j=true := by
  have h : ∀ (i : Fin 11) (j : Fin 12), IsEdge SixCase32H (SixCase32L i) (SixCase32R j) ↔ SixCase32Adj i j=true := by decide
  exact h i j
lemma SixCase32Edge_RL (j : Fin 12) (i : Fin 11) : IsEdge SixCase32H (SixCase32R j) (SixCase32L i) ↔ SixCase32Adj i j=true := by
  have h : ∀ (i : Fin 11) (j : Fin 12), IsEdge SixCase32H (SixCase32R j) (SixCase32L i) ↔ SixCase32Adj i j=true := by decide
  exact h i j

lemma SixCase32EdgePhaseRow0 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase32Adj 0 k=true) :
    θ (SixCase32L 0) (SixCase32R k) + SixCase32Gauge θ (SixCase32L 0) - SixCase32Gauge θ (SixCase32R k) =
      dotVec (SixCase32Vec 0 k) (SixCase32Flux θ) := by
  fin_cases k <;> simp [SixCase32Adj] at h <;>
    simp [SixCase32L,SixCase32R,SixCase32Gauge,SixCase32Vec,SixCase32Flux,dotVec,zeroVec] <;> try ring

lemma SixCase32EdgePhaseRow1 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase32Adj 1 k=true) :
    θ (SixCase32L 1) (SixCase32R k) + SixCase32Gauge θ (SixCase32L 1) - SixCase32Gauge θ (SixCase32R k) =
      dotVec (SixCase32Vec 1 k) (SixCase32Flux θ) := by
  fin_cases k <;> simp [SixCase32Adj] at h <;>
    simp [SixCase32L,SixCase32R,SixCase32Gauge,SixCase32Vec,SixCase32Flux,dotVec,zeroVec] <;> try ring

lemma SixCase32EdgePhaseRow2 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase32Adj 2 k=true) :
    θ (SixCase32L 2) (SixCase32R k) + SixCase32Gauge θ (SixCase32L 2) - SixCase32Gauge θ (SixCase32R k) =
      dotVec (SixCase32Vec 2 k) (SixCase32Flux θ) := by
  fin_cases k <;> simp [SixCase32Adj] at h <;>
    simp [SixCase32L,SixCase32R,SixCase32Gauge,SixCase32Vec,SixCase32Flux,dotVec,zeroVec] <;> try ring

lemma SixCase32EdgePhaseRow3 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase32Adj 3 k=true) :
    θ (SixCase32L 3) (SixCase32R k) + SixCase32Gauge θ (SixCase32L 3) - SixCase32Gauge θ (SixCase32R k) =
      dotVec (SixCase32Vec 3 k) (SixCase32Flux θ) := by
  fin_cases k <;> simp [SixCase32Adj] at h <;>
    simp [SixCase32L,SixCase32R,SixCase32Gauge,SixCase32Vec,SixCase32Flux,dotVec,zeroVec] <;> try ring

lemma SixCase32EdgePhaseRow4 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase32Adj 4 k=true) :
    θ (SixCase32L 4) (SixCase32R k) + SixCase32Gauge θ (SixCase32L 4) - SixCase32Gauge θ (SixCase32R k) =
      dotVec (SixCase32Vec 4 k) (SixCase32Flux θ) := by
  fin_cases k <;> simp [SixCase32Adj] at h <;>
    simp [SixCase32L,SixCase32R,SixCase32Gauge,SixCase32Vec,SixCase32Flux,dotVec,zeroVec] <;> try ring

lemma SixCase32EdgePhaseRow5 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase32Adj 5 k=true) :
    θ (SixCase32L 5) (SixCase32R k) + SixCase32Gauge θ (SixCase32L 5) - SixCase32Gauge θ (SixCase32R k) =
      dotVec (SixCase32Vec 5 k) (SixCase32Flux θ) := by
  fin_cases k <;> simp [SixCase32Adj] at h <;>
    simp [SixCase32L,SixCase32R,SixCase32Gauge,SixCase32Vec,SixCase32Flux,dotVec,zeroVec] <;> try ring

lemma SixCase32EdgePhaseRow6 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase32Adj 6 k=true) :
    θ (SixCase32L 6) (SixCase32R k) + SixCase32Gauge θ (SixCase32L 6) - SixCase32Gauge θ (SixCase32R k) =
      dotVec (SixCase32Vec 6 k) (SixCase32Flux θ) := by
  fin_cases k <;> simp [SixCase32Adj] at h <;>
    simp [SixCase32L,SixCase32R,SixCase32Gauge,SixCase32Vec,SixCase32Flux,dotVec,zeroVec] <;> try ring

lemma SixCase32EdgePhaseRow7 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase32Adj 7 k=true) :
    θ (SixCase32L 7) (SixCase32R k) + SixCase32Gauge θ (SixCase32L 7) - SixCase32Gauge θ (SixCase32R k) =
      dotVec (SixCase32Vec 7 k) (SixCase32Flux θ) := by
  fin_cases k <;> simp [SixCase32Adj] at h <;>
    simp [SixCase32L,SixCase32R,SixCase32Gauge,SixCase32Vec,SixCase32Flux,dotVec,zeroVec] <;> try ring

lemma SixCase32EdgePhaseRow8 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase32Adj 8 k=true) :
    θ (SixCase32L 8) (SixCase32R k) + SixCase32Gauge θ (SixCase32L 8) - SixCase32Gauge θ (SixCase32R k) =
      dotVec (SixCase32Vec 8 k) (SixCase32Flux θ) := by
  fin_cases k <;> simp [SixCase32Adj] at h <;>
    simp [SixCase32L,SixCase32R,SixCase32Gauge,SixCase32Vec,SixCase32Flux,dotVec,zeroVec] <;> try ring

lemma SixCase32EdgePhaseRow9 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase32Adj 9 k=true) :
    θ (SixCase32L 9) (SixCase32R k) + SixCase32Gauge θ (SixCase32L 9) - SixCase32Gauge θ (SixCase32R k) =
      dotVec (SixCase32Vec 9 k) (SixCase32Flux θ) := by
  fin_cases k <;> simp [SixCase32Adj] at h <;>
    simp [SixCase32L,SixCase32R,SixCase32Gauge,SixCase32Vec,SixCase32Flux,dotVec,zeroVec] <;> try ring

lemma SixCase32EdgePhaseRow10 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase32Adj 10 k=true) :
    θ (SixCase32L 10) (SixCase32R k) + SixCase32Gauge θ (SixCase32L 10) - SixCase32Gauge θ (SixCase32R k) =
      dotVec (SixCase32Vec 10 k) (SixCase32Flux θ) := by
  fin_cases k <;> simp [SixCase32Adj] at h <;>
    simp [SixCase32L,SixCase32R,SixCase32Gauge,SixCase32Vec,SixCase32Flux,dotVec,zeroVec] <;> try ring

lemma SixCase32Edge_phase (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) (i : Fin 11) (j : Fin 12) (h : SixCase32Adj i j=true) :
    θ (SixCase32L i) (SixCase32R j) + SixCase32Gauge θ (SixCase32L i) - SixCase32Gauge θ (SixCase32R j) =
      dotVec (SixCase32Vec i j) (SixCase32Flux θ) := by
  fin_cases i
  · exact SixCase32EdgePhaseRow0 θ j h
  · exact SixCase32EdgePhaseRow1 θ j h
  · exact SixCase32EdgePhaseRow2 θ j h
  · exact SixCase32EdgePhaseRow3 θ j h
  · exact SixCase32EdgePhaseRow4 θ j h
  · exact SixCase32EdgePhaseRow5 θ j h
  · exact SixCase32EdgePhaseRow6 θ j h
  · exact SixCase32EdgePhaseRow7 θ j h
  · exact SixCase32EdgePhaseRow8 θ j h
  · exact SixCase32EdgePhaseRow9 θ j h
  · exact SixCase32EdgePhaseRow10 θ j h

lemma SixCase32Diag : ∀ i, SixCase32M i i = Entry.diag ((common SixCase32Adj i i).card : ℤ) := by
  intro i;fin_cases i <;> decide +kernel

lemma SixCase32OffRow0 : ∀ k, (0:Fin 11)≠k →
    (common SixCase32Adj (0:Fin 11) k=∅ ∧ SixCase32M (0:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase32Adj (0:Fin 11) k={j} ∧ SixCase32M (0:Fin 11) k=Entry.off (addVec (SixCase32Vec (0:Fin 11) j) (negVec (SixCase32Vec k j))) := by decide +kernel

lemma SixCase32OffRow1 : ∀ k, (1:Fin 11)≠k →
    (common SixCase32Adj (1:Fin 11) k=∅ ∧ SixCase32M (1:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase32Adj (1:Fin 11) k={j} ∧ SixCase32M (1:Fin 11) k=Entry.off (addVec (SixCase32Vec (1:Fin 11) j) (negVec (SixCase32Vec k j))) := by decide +kernel

lemma SixCase32OffRow2 : ∀ k, (2:Fin 11)≠k →
    (common SixCase32Adj (2:Fin 11) k=∅ ∧ SixCase32M (2:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase32Adj (2:Fin 11) k={j} ∧ SixCase32M (2:Fin 11) k=Entry.off (addVec (SixCase32Vec (2:Fin 11) j) (negVec (SixCase32Vec k j))) := by decide +kernel

lemma SixCase32OffRow3 : ∀ k, (3:Fin 11)≠k →
    (common SixCase32Adj (3:Fin 11) k=∅ ∧ SixCase32M (3:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase32Adj (3:Fin 11) k={j} ∧ SixCase32M (3:Fin 11) k=Entry.off (addVec (SixCase32Vec (3:Fin 11) j) (negVec (SixCase32Vec k j))) := by decide +kernel

lemma SixCase32OffRow4 : ∀ k, (4:Fin 11)≠k →
    (common SixCase32Adj (4:Fin 11) k=∅ ∧ SixCase32M (4:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase32Adj (4:Fin 11) k={j} ∧ SixCase32M (4:Fin 11) k=Entry.off (addVec (SixCase32Vec (4:Fin 11) j) (negVec (SixCase32Vec k j))) := by decide +kernel

lemma SixCase32OffRow5 : ∀ k, (5:Fin 11)≠k →
    (common SixCase32Adj (5:Fin 11) k=∅ ∧ SixCase32M (5:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase32Adj (5:Fin 11) k={j} ∧ SixCase32M (5:Fin 11) k=Entry.off (addVec (SixCase32Vec (5:Fin 11) j) (negVec (SixCase32Vec k j))) := by decide +kernel

lemma SixCase32OffRow6 : ∀ k, (6:Fin 11)≠k →
    (common SixCase32Adj (6:Fin 11) k=∅ ∧ SixCase32M (6:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase32Adj (6:Fin 11) k={j} ∧ SixCase32M (6:Fin 11) k=Entry.off (addVec (SixCase32Vec (6:Fin 11) j) (negVec (SixCase32Vec k j))) := by decide +kernel

lemma SixCase32OffRow7 : ∀ k, (7:Fin 11)≠k →
    (common SixCase32Adj (7:Fin 11) k=∅ ∧ SixCase32M (7:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase32Adj (7:Fin 11) k={j} ∧ SixCase32M (7:Fin 11) k=Entry.off (addVec (SixCase32Vec (7:Fin 11) j) (negVec (SixCase32Vec k j))) := by decide +kernel

lemma SixCase32OffRow8 : ∀ k, (8:Fin 11)≠k →
    (common SixCase32Adj (8:Fin 11) k=∅ ∧ SixCase32M (8:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase32Adj (8:Fin 11) k={j} ∧ SixCase32M (8:Fin 11) k=Entry.off (addVec (SixCase32Vec (8:Fin 11) j) (negVec (SixCase32Vec k j))) := by decide +kernel

lemma SixCase32OffRow9 : ∀ k, (9:Fin 11)≠k →
    (common SixCase32Adj (9:Fin 11) k=∅ ∧ SixCase32M (9:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase32Adj (9:Fin 11) k={j} ∧ SixCase32M (9:Fin 11) k=Entry.off (addVec (SixCase32Vec (9:Fin 11) j) (negVec (SixCase32Vec k j))) := by decide +kernel

lemma SixCase32OffRow10 : ∀ k, (10:Fin 11)≠k →
    (common SixCase32Adj (10:Fin 11) k=∅ ∧ SixCase32M (10:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase32Adj (10:Fin 11) k={j} ∧ SixCase32M (10:Fin 11) k=Entry.off (addVec (SixCase32Vec (10:Fin 11) j) (negVec (SixCase32Vec k j))) := by decide +kernel

lemma SixCase32Off : ∀ i k, i≠k →
    (common SixCase32Adj i k=∅ ∧ SixCase32M i k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase32Adj i k={j} ∧ SixCase32M i k=Entry.off (addVec (SixCase32Vec i j) (negVec (SixCase32Vec k j))) := by
  intro i
  fin_cases i
  · exact SixCase32OffRow0
  · exact SixCase32OffRow1
  · exact SixCase32OffRow2
  · exact SixCase32OffRow3
  · exact SixCase32OffRow4
  · exact SixCase32OffRow5
  · exact SixCase32OffRow6
  · exact SixCase32OffRow7
  · exact SixCase32OffRow8
  · exact SixCase32OffRow9
  · exact SixCase32OffRow10

lemma SixCase32NoDiag (i k : Fin 11) (d : ℤ) (h : SixCase32M i k=Entry.diag d) : i=k := by
  by_contra hn
  rcases SixCase32Off i k hn with ⟨_, hz⟩ | ⟨j,_,ho⟩
  · rw [hz] at h; contradiction
  · rw [ho] at h; contradiction

theorem SixCase32BoundFromPolys
    (up : UPoly) (cert : List CertRow)
    (detEq : detFuel 11 SixCase32M (List.finRange 11) 0 = up)
    (compEq : normUP up = normCert cert)
    (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) (hskew : ∀ u v, θ v u = -θ u v) :
    traceAbs (hamiltonian SixCase32H θ) ≤ traceAbs (hamiltonian SixCase32H fun _ _ => 0) := by
  rw [← OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1.traceAbs_gauge SixCase32H θ (SixCase32Gauge θ)]
  let B := codedB SixCase32Adj SixCase32Vec
  have hrew : ∀ φ : Fin 6 → ℝ, ∀ θ' : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
      (∀ u v, θ' v u = -θ' u v) →
      (∀ i j, SixCase32Adj i j = true → θ' (SixCase32L i) (SixCase32R j) = dotVec (SixCase32Vec i j) φ) →
      traceAbs (hamiltonian SixCase32H θ') = traceAbs (Matrix.fromBlocks (0 : Matrix (Fin 11) (Fin 11) ℂ) (B φ) (B φ)ᴴ (0 : Matrix (Fin 12) (Fin 12) ℂ)) := by
    intro φ θ' hsk' hph'
    apply traceAbs_reindex_eq SixCase32Equiv
    ext x y
    rcases x with i | j <;> rcases y with k | l
    · simp [Matrix.reindex_apply, Matrix.submatrix_apply, SixCase32Equiv, SixCase32V, hamiltonian, SixCase32Edge_LL]
    · change hamiltonian SixCase32H θ' ⟨SixCase32L i, SixCase32V_mem (Sum.inl i)⟩ ⟨SixCase32R l, SixCase32V_mem (Sum.inr l)⟩ = B φ i l
      simp only [hamiltonian, SixCase32Edge_LR, B,codedB,phaseEntry]
      split_ifs with h
      · rw [hph' i l h]
      · rfl
    · change hamiltonian SixCase32H θ' ⟨SixCase32R j, SixCase32V_mem (Sum.inr j)⟩ ⟨SixCase32L k, SixCase32V_mem (Sum.inl k)⟩ = star (B φ k j)
      simp only [hamiltonian, SixCase32Edge_RL, B,codedB,phaseEntry]
      split_ifs with h
      · rw [hsk' (SixCase32L k) (SixCase32R j), hph' k j h]
        exact sixScalarConjugate (dotVec (SixCase32Vec k j) φ)
      · simp
    · simp [Matrix.reindex_apply, Matrix.submatrix_apply, SixCase32Equiv, SixCase32V, hamiltonian, SixCase32Edge_RR]
  rw [hrew (SixCase32Flux θ) (fun u v => θ u v + SixCase32Gauge θ u - SixCase32Gauge θ v) (fun u v => by rw [hskew v u]; ring) (fun i j h => SixCase32Edge_phase θ i j h)]
  rw [hrew (fun _ => 0) (fun _ _ => 0) (fun _ _ => by ring) (fun i j _ => by simp [dotVec])]
  apply traceAbs_bipartite_le_of_det_le
  intro t ht
  have hd : ∀ φ : Fin 6 → ℝ, (Matrix.det ((1 : Matrix (Fin 11) (Fin 11) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B φ * (B φ)ᴴ))).re = evalUPR φ up (t ^ 2) := by
    intro φ
    have H := detFuel_eq_det (M := SixCase32M) (φ := φ) (u := ((t ^ 2 : ℝ) : ℂ)) (A := B φ * (B φ)ᴴ)
      (fun i => ⟨_, SixCase32Diag i⟩) SixCase32NoDiag
      (fun i k => BBH_eq SixCase32Adj SixCase32Vec SixCase32M SixCase32Diag SixCase32Off φ i k)
    rw [← H, detEq,evalUP_re]
  rw [hd (SixCase32Flux θ), hd (fun _ => 0)]
  exact evalUPR_le_cert (SixCase32Flux θ) up cert (t^2) (sq_nonneg t) compEq

end Astra2.BenzenoidSix
end
namespace Astra2.BenzenoidSix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
theorem SixCase32ActualBound
    (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (hskew : ∀ u v, θ v u = -θ u v) :
    traceAbs (hamiltonian SixCase32H θ) ≤ traceAbs (hamiltonian SixCase32H fun _ _=>0) := by
  apply SixCase32BoundFromPolys SixGap32UP SixGap32Cert _ SixGap32CompEq θ hskew
  have hm : SixCase32M=SixDet32M := rfl
  have hu : SixDet32UP=SixGap32UP := rfl
  rw [hm,←hu]
  exact SixDet32Eq

end Astra2.BenzenoidSix

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy Astra2.BenzenoidSix in
theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H3 := by
  constructor
  · intro θ hθ
    exact SixCase22ActualBound θ hθ
  · intro θ hθ
    exact SixCase32ActualBound θ hθ
